-- SPDX-License-Identifier: AGPL-3.0-only
import Std.Data.HashMap

-- CSV records may contain quoted commas and doubled quotes. The input
-- tables have one physical line per record and a mandatory header.
def parseRow (s : String) : Option (Array String) := do
  let mut cells := #[]
  let mut cell := ""
  let mut quoted := false
  let mut closing := false
  for c in s.toList do
    if quoted then
      if c = '"' then
        quoted := false
        closing := true
      else
        cell := cell.push c
    else if c = ',' then
      cells := cells.push cell
      cell := ""
      closing := false
    else if c = '"' && (closing || cell.isEmpty) then
      if closing then cell := cell.push '"'
      quoted := true
      closing := false
    else
      guard (!closing)
      cell := cell.push c
  guard (!quoted)
  return cells.push cell

def quoteCell (s : String) : String :=
  if s.contains ',' || s.contains '"' then
    "\"" ++ s.replace "\"" "\"\"" ++ "\""
  else s

structure Customer where
  region : String
  tier : String
  deriving Inhabited

abbrev Table := Std.HashMap Nat Customer

def readCustomers (path : String) : IO Table := do
  let rows := (← IO.FS.readFile path).splitOn "\n"
  unless rows.head? == some "id,name,region,tier" do
    throw (IO.userError "unexpected customers schema")
  let mut table : Table := {}
  for line in rows.drop 1 do
    if line.isEmpty then continue
    let some row := parseRow line | throw (IO.userError "invalid customer row")
    unless row.size = 4 do throw (IO.userError "customer column count")
    let some key := row[0]!.toNat? | throw (IO.userError "customer key")
    if table.contains key then throw (IO.userError "duplicate customer")
    table := table.insert key ⟨row[2]!,row[3]!⟩
  return table

structure Group where
  orders : Nat := 0
  revenue : Nat := 0
  largest : Nat := 0
  deriving Inhabited

def Group.add (g : Group) (value : Nat) : Group :=
  ⟨g.orders+1,g.revenue+value,max g.largest value⟩

abbrev Key := String × String
abbrev Groups := Std.HashMap Key Group

-- WHERE state='paid' AND cents>=1000 AND tier!='trial'
-- INNER JOIN customers ON customer_id=id GROUP BY region,category
def query (path : String) (customers : Table) : IO Groups := do
  let rows := (← IO.FS.readFile path).splitOn "\n"
  unless rows.head? == some "order_id,customer_id,category,cents,state" do
    throw (IO.userError "unexpected orders schema")
  let mut groups : Groups := {}
  for line in rows.drop 1 do
    if line.isEmpty then continue
    let some row := parseRow line | throw (IO.userError "invalid order")
    unless row.size = 5 do throw (IO.userError "order column count")
    if row[4]! != "paid" then continue
    let some value := row[3]!.toNat? | throw (IO.userError "invalid cents")
    if value < 1000 then continue
    let some customerId := row[1]!.toNat? | throw (IO.userError "foreign key")
    let some customer := customers[customerId]? | continue
    if customer.tier = "trial" then continue
    let key := (customer.region,row[2]!)
    groups := groups.insert key ((groups.getD key {}).add value)
  return groups

abbrev ResultRow := Key × Group

def before (a b : ResultRow) : Bool :=
  if a.2.revenue != b.2.revenue then a.2.revenue > b.2.revenue
  else if a.1.1 != b.1.1 then a.1.1 < b.1.1
  else a.1.2 <= b.1.2

def topK (groups : Groups) (k : Nat) : List ResultRow :=
  (groups.toList.mergeSort before).take k

def render (row : ResultRow) : String :=
  let ((region,category),g) := row
  String.intercalate "," [
    quoteCell region,quoteCell category,
    toString g.orders,toString g.revenue,
    toString (g.revenue / g.orders),toString g.largest ]

def writeRows (path : String) (rows : List ResultRow) : IO Nat := do
  let header := "region,category,count,revenue_cents,avg_cents,largest_cents"
  let body := String.intercalate "\n" (header :: rows.map render)
  IO.FS.writeFile path (body ++ "\n")
  return rows.foldl (fun n row => n + row.2.revenue) 0

def main (args : List String) : IO UInt32 := do
  let [orders,customers,dst,limit] := args
    | IO.eprintln "usage: join orders.csv customers.csv result.csv K"
      return 2
  let some k := limit.toNat?
    | IO.eprintln "expected a decimal row limit"
      return 2
  let table ← readCustomers customers
  let grouped ← query orders table
  let rows := topK grouped k
  let revenue ← writeRows dst rows
  IO.println s!"{table.size} customers, {grouped.size} groups, top {rows.length}: {revenue}"
  return 0
