module

public import PR.Client
-- The offline CLI suite runs this file through lean --run.
meta import PR.Client

public def main (args : List String) : IO UInt32 := PR.run args
