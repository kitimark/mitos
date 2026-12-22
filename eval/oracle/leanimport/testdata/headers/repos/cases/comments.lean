/- outer import Decoy.One
  /- inner -/ import Decoy.Two
-/
module -- import Decoy.Three

-- import Decoy.Four
import /- import Decoy.Five -/ A.One -- import Decoy.Six
public /- /- -/ import Decoy.Seven -/ meta
  import
    A.Two

/-! import Decoy.Eight -/
def text := "import Decoy.Nine"
