#!/bin/sh
# Starts the reader. `APP` is the folder that it was built into. Node keeps the compiled TypeScript there, which saves half of the time.
app="${0%/*}/APP"
NODE_COMPILE_CACHE="$app/cache" exec node "$app/js/main.js" "$@"
