import Closures

-- Distinct interpreter lifetimes. The second command removes and eventually
-- drops the last owner of the first interpreter's captured native code.
#eval Closures.store
#eval Closures.check
