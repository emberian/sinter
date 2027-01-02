-- SPDX-License-Identifier: AGPL-3.0-only
/-! A fresh checked executable build, without serializing an argument list. -/
namespace Sinter

structure NativeJob where
  library : Array String
  files : Array String
  entry : String
  output : System.FilePath
  jobs : Nat
  allowPartial : Bool
  profile : Bool
  allowFfi : Bool
  linkLibs : List String

abbrev NativeRunner := NativeJob → IO IO.Process.Output

end Sinter
