# A strict finite-state transduct of the Thue–Morse word

**The Thue–Morse word is not prime under finite-state transduction.** Take consecutive differences modulo two, then delete every third symbol. The resulting word is aperiodic, and no deterministic finite-state transducer can recover Thue–Morse from it. A transition may emit any finite word, including the empty word.

[Read the four-page proof](thue-morse.pdf) · [Check the main theorem](Morse.lean#L115-L136) · [Inspect the machine model](Morse/Streams.lean#L70-L184)

[Marcel Horbach](https://zenodo.org/records/23033078) proved this first, in September 2026. There is an earlier Lean proof on [Jörg Endrullis’s page](https://joerg.endrullis.de/research/finite-state-transducers/), Theorem 4.9 of the note there. This repository gives another one.

The question is [Jeffrey Shallit’s problem 11](https://cs.uwaterloo.ca/~shallit/Talks/bc4.pdf#page=37) and [questions 17 and 18 of Endrullis, Klop, Saarela and Whiteland](https://joerg.endrullis.de/assets/papers/streams-degrees-transducibility-2015.pdf#page=12). They proposed the deletion example in question 18.

## The witness

Each group below shows three consecutive differences and the two letters retained.

```text
sigma   101  110  101  011  101  110  …
tau     10   11   10   01   10   11   …
```

Grouping the retained letters into pairs gives a substitution on three letters. Large substituted blocks share long prefixes and suffixes. At certain block boundaries a putative inverse machine returns to the same state. The letters around those boundaries force one particular output symbol to stay fixed. The spacing of repeated factors in the period-doubling word forces that same symbol to alternate.

## Verification

With [Elan](https://github.com/leanprover/elan) installed, run these commands in the repository root. The toolchain and manifest pin Lean and Mathlib to 4.36.0.

```sh
lake exe cache get
lake build Morse
lake env lean Morse.lean
```

The last command lists the axioms for five results. The main theorem uses only `propext`, `Classical.choice` and `Quot.sound`. To replay the compiled declarations and their dependencies from an empty environment, run `lake env leanchecker --fresh Morse`.

| File | Result |
| --- | --- |
| [Streams](Morse/Streams.lean) | Transducers, unbounded output, composition and primality |
| [Words](Morse/Words.lean) | Thue–Morse recurrence, differences and aperiodicity of the retained word |
| [Blocks](Morse/Blocks.lean) | Pair substitution and common ends of large blocks |
| [States](Morse/States.lean) and [Returns](Morse/Returns.lean) | Permutations on a stable state set and returns after bounded odd numbers of blocks |
| [Lengths](Morse/Lengths.lean) and [Rigidity](Morse/Rigidity.lean) | Finite integer bounds that force an exact identity between consecutive output lengths |
| [Alignment](Morse/Alignment.lean) | Alignment of equal factors and the contradiction at a return boundary |
| [Morse](Morse.lean) | Explicit machines and the strict inequality of degrees |

The [paper source](thue-morse.tex) builds with two runs of `pdflatex thue-morse.tex`.
