import Mitos.Impl.JsonText

namespace Mitos.Refute
open Mitos Mitos.JsonText

theorem ws_nil : Ws [] := by simp [Ws]

def lim : Limits := ⟨0, 0⟩
def v : Value := .str "/"
def text : List Char := ['"', '\\', '/', '"']

theorem text_denotes : Denotes v text.utf8Encode :=
  ⟨[], _, [], ws_nil, .str (.mk (t := ['\\', '/']) (.cons (s := ['\\', '/']) .slash .nil)), ws_nil, rfl⟩

theorem read_exact : ¬ ReadExact Impl.JsonText.read := by
  intro h
  have hr : (Impl.JsonText.read lim text.utf8Encode).isNone = true := by decide +kernel
  rw [(h lim v _).2 ⟨text_denotes, by decide⟩] at hr
  cases hr

end Mitos.Refute
