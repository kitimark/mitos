def first (ws : List String) : Bool :=
  match ws with
  | "lake" :: "build" :: _ => true
  | _ => false

def second : List String → Nat
  | "exe" :: _ => 0
  | "--dir" :: _ :: ws => second ws
  | _ :: ws => second ws
  | [] => 1
termination_by ws => ws.length

theorem second_exe (ws : List String) : second ("exe" :: ws) = 0 := by unfold second; split <;> simp_all
theorem second_nil : second [] = 1 := by simp [second]
