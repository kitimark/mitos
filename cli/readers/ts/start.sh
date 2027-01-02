#!/bin/sh
# Starts the reader. `APP` is the folder that it was built into.
# Node gives a program 2 to 4 GB, and the type checker needs more for a large repository. So it may have three quarters of the memory that is here.
case "$NODE_OPTIONS" in
  *max-old-space-size*) heap= ;;
  *) heap=--max-old-space-size=$(node -p 'Math.floor(Math.min(os.totalmem(), process.constrainedMemory?.() || Infinity) * 0.75 / 2 ** 20)') ;;
esac
# Node keeps the compiled code of the reader and of TypeScript there, which saves a third of the time for a small project.
NODE_COMPILE_CACHE="${NODE_COMPILE_CACHE:-$(dirname "$0")/APP/cache}"
export NODE_COMPILE_CACHE
# Most of what the type checker makes is soon gone. With more room for new objects Node looks through the old ones less often. Four times as much is 3% faster, and takes 450 MB more
# for a project with 274 files.
node --no-warnings --max-semi-space-size=32 $heap "$(dirname "$0")/APP/start.ts" "$@"
code=$?
if [ $code -eq 134 ]; then
  echo "Node ran out of memory while it read the TypeScript. NODE_OPTIONS=--max-old-space-size=<MB> gives it more, if this machine has it." >&2
fi
exit $code
