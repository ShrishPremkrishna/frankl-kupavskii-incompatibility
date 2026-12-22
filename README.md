# Incompatible intersection properties: a proof of a conjecture of Frankl and Kupavskii

Shrish Premkrishna · December 22, 2026

[Read the paper (PDF, 10 pages)](paper/frankl-kupavskii.pdf) · [TeX source](paper/frankl-kupavskii.tex)

Take a family of subsets of an $n$-element set in which any $r\ge3$ members have at least $s\ge1$ common points. How much smaller does the largest such family become if any two members must also have at least $t$ common points?

The paper shows that for every $t$ that is large in terms of $r$ and $s$, the limiting maximum density is cut exactly in half. In the words of Frankl and Kupavskii the two properties are *incompatible*: in the limit one cannot do better than intersect two families that are largest for the two properties separately. For $r=3$ this is their conjecture. It was known for $s=1$ ([Frankl and Kupavskii](https://doi.org/10.1007/s00493-019-4064-6), and [Banerjee](https://doi.org/10.1007/s00493-024-00105-3) with the best possible $t\ge3$) and [open for every $s\ge2$](https://arxiv.org/abs/2305.05481).

**What is new.** The main step is due to Yulai Ma. In a [preprint of December 17, 2026](https://arxiv.org/abs/2612.29659v1) he solved the Erdős–Frankl conjecture on $r$-wise $s$-intersecting families and proved a stability theorem for it. (Frankl, Wang, Yang and Zhang had solved the case $r\ge5$ in a [preprint of December 16](https://arxiv.org/abs/2612.26851).) With his stability theorem, the conjecture follows from a lemma on three cross-intersecting families and a short comparison. These two are the contribution of this paper. So that it does not depend on a preprint that has not been refereed, the paper also proves the part of Ma's results that it needs, by his method, in a range where it becomes simpler.

The value of the limit (Corollary 2) uses Ma's main theorem. The paper does not look for a good value of the threshold for $t$, and the one that the proof gives is very large.

**Provenance.** AI agents (OpenAI Codex and Anthropic Claude) produced the arguments, the literature search and the manuscript. No person has checked them as of the date above. The literature search was incomplete and no claim of priority is made.

The paper is licensed under [CC BY 4.0](paper/LICENSE). `make pdf` rebuilds it with TeX Live.
