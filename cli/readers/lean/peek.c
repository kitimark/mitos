// What kind of object of Lean this is, and its parts. Peek.lean walks with it through an entry whose type nobody knows.
#include <lean/lean.h>

// 0 to 243: a constructor. 255: a number and no object.
LEAN_EXPORT uint8_t mitos_tag(b_lean_obj_arg o) { return lean_is_scalar(o) ? 255 : lean_ptr_tag(o); }

// How many parts a constructor has, and how many bytes of plain data behind them.
LEAN_EXPORT uint32_t mitos_parts(b_lean_obj_arg o) { return lean_ctor_num_objs(o); }
LEAN_EXPORT uint32_t mitos_bytes(b_lean_obj_arg o) { return lean_object_byte_size(o) - sizeof(lean_object) - 8 * lean_ctor_num_objs(o); }

LEAN_EXPORT lean_obj_res mitos_part(b_lean_obj_arg o, uint32_t i) { lean_object * x = lean_ctor_get(o, i); lean_inc(x); return x; }

LEAN_EXPORT lean_obj_res mitos_behind(b_lean_obj_arg o) { lean_object * x = lean_thunk_get(o); lean_inc(x); return x; }
