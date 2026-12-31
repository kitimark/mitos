GOAL. The owner wants a proper command interface for `mitos` (issue 1970), designed from what agents really do, with and without `mitos`: each step with grep, sed, rg, cat, git and own scripts in Python, Node or Lean, how much text comes back, how long it stays in the context, and which general patterns one short command could replace. Not only "who uses X".

RULES. Read only: push nothing, post nothing, no new trial runs, no agents. The trial questions and transcripts are private: they stay on your machine. In your reply name forms and counts; mark an example that must stay private. Keep your own output small: write to files, read the parts you need. Label numbers as measured, inferred or guess. Reply to the root session with send_message, one message under 14,000 characters.

YOUR PART: the saved test runs of both rounds (leave out your own conversation). 
1. Run the script for each arm apart (plain, gopls if you have it, mitos-old, mitos-new) and send each summary.json without its `sequences`. If your scorer has the marks, also split right and wrong answers.
2. For each arm: steps, tokens back and carry for each run (median), and at which step the final answer was already known if you can tell. What do the steps after that do?
3. Read 12 runs of each arm in full, drawn by a fixed seed. Write down for each step what the agent wanted to know. From that make the list of information needs, in plain words with counts, such as "the body of this function", "where is it defined", "who uses it", "outline of a file", "is this line in a test", "what does the project look like".
4. For each need: the usual command sequence, median calls and tokens, and the smallest answer that would have been enough (tokens, estimated).
5. When was `mitos` not called although it was there, and what was asked instead? When it was called, what did the next step fetch that the answer could have had?
6. All scripts (scripts.txt): group them by purpose with counts, and give the general form of the five most common ones.

THE SCRIPT is steps.py in this folder. `python3 steps.py <label> <out folder> <files>` writes rows.tsv, scripts.txt and summary.json. If it sorts something wrong for your runs, fix your copy and say what you changed.
