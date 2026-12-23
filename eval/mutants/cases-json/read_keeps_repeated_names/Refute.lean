import Mitos.Impl.JsonText

namespace Mitos.Refute
open Mitos Mitos.JsonText

theorem ws_nil : Ws [] := by simp [Ws]

theorem name : StrText "a" ['"', 'a', '"'] :=
  .mk (t := ['a']) (.cons (s := ['a']) (.raw (by decide) (by decide) (by decide)) .nil)

def lim : Limits := ⟨1, 0⟩
def v : Value := .obj [("a", .bool true), ("a", .bool true)]
def text : List Char := "{\"a\":true,\"a\":true}".toList

theorem text_denotes : Denotes v text.utf8Encode :=
  ⟨[], _, [], ws_nil, .obj (.cons ws_nil name ws_nil ws_nil .true ws_nil
    (.one ws_nil name ws_nil ws_nil .true ws_nil)), ws_nil, rfl⟩

theorem read_refuses : ¬ ReadRefuses Impl.JsonText.read := by
  intro h
  have hr : (Impl.JsonText.read lim text.utf8Encode).isSome = true := by decide +kernel
  rw [h lim v _ text_denotes (by decide)] at hr
  cases hr

end Mitos.Refute
