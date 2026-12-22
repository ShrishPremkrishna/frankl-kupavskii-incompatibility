# Incompatible intersection properties: a proof of a conjecture of Frankl and Kupavskii

Shrish Premkrishna · December 22, 2026

[Read the paper (PDF, 11 pages)](paper/frankl-kupavskii.pdf) · [TeX source](paper/frankl-kupavskii.tex) · [Check the Lean proof](lean/README.md)

Take a family of subsets of an $n$-element set in which any $r\ge3$ members have at least $s\ge1$ common points. How much smaller does the largest such family become if any two members must also have at least $t$ common points?

The paper shows that for every $t$ that is large in terms of $r$ and $s$, the limiting maximum density is cut exactly in half. Frankl and Kupavskii call two such properties *incompatible*: in the limit one cannot do better than intersect two families that are largest for the two properties separately. For $r=3$ the result is their conjecture.

**The conjecture.** We quote it from [Banerjee's paper](https://doi.org/10.1007/s00493-024-00105-3) (Combinatorica 44, 2024, open access), where it is Conjecture 2 in Section 4 and is attributed to Frankl and Kupavskii:

> For every integer $s\ge1$ there exists an integer $t_0(s)$ such that for all $t\ge t_0(s)$, the properties of being 3-wise $s$-intersecting and $t$-intersecting are incompatible.

The definition of incompatible is from the same page. We have not seen the published version of [their own paper](https://doi.org/10.1007/s00493-019-4064-6), and its preprint does not contain the conjecture. They proved the case $s=1$ for $t\ge32$. Banerjee proved it for $t\ge3$, which is best possible, and noted that the conjecture was open for all other $s$.

**What is new.** The main step is due to Yulai Ma. In a [preprint of December 17, 2026](https://arxiv.org/abs/2612.29659v1) Ma solved the Erdős–Frankl conjecture on $r$-wise $s$-intersecting families and proved a stability theorem for it. With that stability theorem, the conjecture of Frankl and Kupavskii follows from a lemma on three cross-intersecting families and a short comparison. These two are the contribution of this paper. So that it does not depend on a preprint that has not been refereed, the paper also proves the part of Ma's results that it needs, by the same method, in a range where it becomes simpler.

**Related work on the Erdős–Frankl conjecture.** Frankl, Wang, Yang and Zhang had solved the case $r\ge5$ in a [preprint of December 16, 2026](https://arxiv.org/abs/2612.26851). The GitHub user wispiANt proved in Lean the largest size and all largest families, first [for $r=3$](https://github.com/wispiANt/lean-proofs/tree/cb549de/erdos-frankl-three) and then [for all $r\ge3$](https://github.com/wispiANt/lean-proofs/tree/90e9dd3d68/erdos-frankl-cross), and [a stability theorem](https://github.com/wispiANt/lean-proofs/tree/2d6a137bc4/tokushige-near-half) for families closed under supersets, all first committed on December 18. We found the last two after the first version of this paper was public. They do not consider a second condition on pairs.

The value of the limit (Corollary 2) uses Ma's main theorem. The paper does not look for a good value of the threshold for $t$, and the one that the proof gives is very large.

**Lean.** Theorem 1 of the paper is `half`, the conjecture is `conjecture`, and its version for every $r\ge3$ is `incompatible`, all in `lean/IncompatibleIntersections/Main.lean`. The definitions are in `Statement.lean` next to it. The proof is complete and uses only the three standard axioms of Lean. It does not assume Ma's theorem or any other result that is not in mathlib. Corollary 2 is not formalized. To check it, install [Elan](https://github.com/leanprover/elan) and run in the folder `lean`:

```sh
lake exe cache get        # prebuilt mathlib, several GB
lake build
lake env lean Audit.lean  # prints the axioms
```

**Provenance.** AI agents (OpenAI Codex and Anthropic Claude) produced the arguments, the Lean proof, the literature search and the manuscript. No person has checked them as of the date above. The literature search was incomplete and no claim of priority is made.

The paper is licensed under [CC BY 4.0](paper/LICENSE), the Lean code under the [MIT license](lean/LICENSE). `make pdf` rebuilds the paper with TeX Live.
