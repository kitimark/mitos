import Lean.Data.Name
import Demo.Impl.Pick

namespace Demo.Names

def full : Nat := Demo.Impl.pick 1
def rooted : Nat := _root_.Demo.Impl.pick 1
def partly : Nat := Impl.pick 1
def explicit : Nat → Nat := @Impl.pick
def escaped : Nat := Demo.Impl.«pick» 1
def projected : Nat := (Impl.pick 1).succ + Impl.pick 2 |>.succ

section
open Demo.Impl
def opened : Nat := pick 1
def «𝕜₁» : Nat := let «𝕜» := 1; pick «𝕜» + pick 2
def shadowed : Nat → Nat := fun pick => pick
def longer : Nat := pickFast (pick' 1)
end

section
open Demo.Impl renaming pick → aim
def renamed : Nat := aim 1
end

section
open Demo.Othr
def othr : Nat := pick 1
end

def member (o : Option Nat) : Option Nat := o.map Impl.pick

def quoted : Lean.Name := ``Impl.pick
def unchecked : Lean.Name := `Demo.Impl.pick

end Demo.Names
