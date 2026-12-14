# What was proved here, in plain language

*A guide for readers who are not mathematicians. Russian version: [FOR_EVERYONE.ru.md](FOR_EVERYONE.ru.md). Technical version: [../README.md](../README.md).*

## The one-page version

Take a network shaped like a Sierpiński triangle, the famous triangle made of ever smaller triangles. In higher dimensions the same pattern exists for tetrahedra and their analogues; mathematicians write $SG_d(m)$ for it, where $d$ is the dimension and $m$ says how many times the pattern has been repeated. Now put a small *twist* on some of the links, so that a signal travelling around a loop comes back rotated. Such a twisted network has a list of characteristic numbers, its *spectrum*, which is what one would "hear" if the network were an instrument.

**The result.** If the twists are arranged in two different ways, the two networks sound different. Not approximately, not in the examples we tried: for **every** dimension $d\geq2$, **every** level $m\geq1$ and **every** twist angle (apart from the trivial one), and an explicit formula says by how much. The proof was checked by the Lean proof assistant, a program that accepts a proof only if every logical step is verified.

## What exactly is claimed

On the cells of the network put a rotation about the $x$, $y$ or $z$ axis (in turn, by cell number modulo $3$) on one link of each cell, and compare with the arrangement where all cells use the same axis. The fourth power of the operator has a trace (the sum of the fourth powers of the eigenvalues); it differs between the two arrangements by

$$-16\,\bigl(N_{\mathrm{diff}}(d)-1\bigr)\,(d+1)^{m-1}\sin^2(\theta/2),$$

where $N_{\mathrm{diff}}(d)$ counts pairs of cells in a block whose axes differ. The expression is not zero, so the spectra are different. Exact statement and the names of the Lean theorems: [README, section 2b](../README.md).

## Why the scale is real

One computer run examines one network. This statement is about all of them at once.

- For $d=2$ and $m=20$ the network has about $3.5\times10^{9}$ cells.
- For $d=100$ and $m=40$ it has about $1.5\times10^{80}$ cells, on the order of the number of atoms in the observable universe (a rough estimate that is usually quoted between $10^{78}$ and $10^{82}$).
- No machine can list such a network, yet the formula above gives the exact difference for it.

A fair comparison is the Rubik's cube. It has about $4.3\times10^{19}$ positions and nobody checks questions about it position by position. Structure (the group of moves) answers questions about all positions simultaneously. Here the structure is geometric: two copies of the pattern meet in at most one point, so every short loop lives inside a single small block, and the whole problem collapses to counting pairs of cells inside one block.

## How to place it, honestly

- It is a **theorem**, not a law of nature. Newton's laws and Einstein's field equations are physical theories, tested against the world for generations. This result belongs to another category: a mathematical statement about a precisely defined family of networks.
- That category has one property physics cannot offer: a proved theorem is true permanently. Euclid's theorems have not been superseded in two thousand years. This is the sense in which the result is a *foundation*: it will not be revised, only used.
- Whether the result is historically important is for later readers to decide. The repository claims what is proved and nothing beyond it.
- Whether such twisted networks describe anything physical (materials, quantum devices) is a separate question. This repository does not claim an answer.

## Facts and their limits

| Statement | Status |
|---|---|
| The difference formula and its non-vanishing, for all $d\geq2$, $m\geq1$ | machine-checked in Lean 4 with Mathlib, built by continuous integration |
| The Lean model of $SG_d(m)$ is the same graph as the one the Python code builds | tested for $d\leq4$, $m\leq3$, not proved in Lean |
| The count $\mathrm{pairCount}(d+1)=2(N_{\mathrm{diff}}-1)$ | machine-checked in Lean, also tested for $d<120$ |
| A physical interpretation | not claimed |

Everything here is meant to be re-run: see the commands in [AI_READING_GUIDE.md](../AI_READING_GUIDE.md).

## Mythology (not a claim)

The picture on the author's profile is a hexagram, two triangles laid over each other, each filled with Sierpiński triangles. The hexagram is the Star of David and, in medieval lore, the Seal of Solomon, the ring said to command spirits. The Sierpiński triangle is a century older than any of this and entirely innocent of magic (Sierpiński described it in 1915).

The author's private joke is the key: *what it opens, no one shuts, and what it closes, no one opens* (an old formula from the prophet Isaiah and the Book of Revelation). Read it as a wink and not as a promise. No ring, no spirits and no mysteries are involved. The only door this repository opens is a closed proof, and the only way to open it is to run the build and see whether it passes.
