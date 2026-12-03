# A full-dimensional circle semigroup from binary zero runs

A point on the circle can be written as a binary fraction. This paper builds a set of such points that contains zero and is closed under addition modulo one. It has Hausdorff dimension one and still misses `1/3`. Its compact pieces allow any ones to be erased and any number of zeros to be prepended.

**Jacob Branch, with OpenAI Codex · Expository preprint · December 2026.** [Read the six-page paper](paper.pdf) · [LaTeX source](paper.tex) · [Main Lean statements](proof/Paper.lean)

## The two arXiv versions

- **February 2018.** Yu's §7 proposes that every proper sum-stable countable union of closed doubling-invariant sets has dimension below one. A counterexample already follows from Furstenberg and Lindenstrauss, Meiri and Peres. Their invariant set has finite sums of measure zero whose dimensions tend to one. Adjoin zero to the union of those sums. The paper gives a direct digit construction and a second derivation using Kwietniak's positive-entropy spacing shift. [Yu v1, p. 8](https://arxiv.org/pdf/1802.04137v1#page=8) · [Lindenstrauss–Meiri–Peres, Corollary 1.2 and p. 877](https://arxiv.org/pdf/math/9905213#page=7) · [Kwietniak, Theorem 25](https://arxiv.org/pdf/1111.0190#page=14)
- **April 2018.** The one-based formula leaves the digit at position `N` free. At `N = 1` a closed piece containing a positive point must accept both inverse branches of doubling. Iterating the branches fills the circle by density. The terminating fractions `3/4 = .11000…` and `7/8 = .11100…` distinguish this rule from a zero prefix, and distinguish one piece from the union in Lemma 4.2. Yu's separately stated condition (3′) allows ordinary halving of the representative. The construction satisfies that condition. [Yu v2, §§1, 3, 4](https://arxiv.org/pdf/1802.04137v2#page=4)

The edition comparison covers the two arXiv texts. The definition and digit indices in the journal edition remain unverified. [Journal bibliographic record](https://doi.org/10.14321/realanalexch.44.1.0101)

## What Lean checks

| Result | Declaration |
|---|---|
| The same explicit nested family has compact pieces, doubling onto each piece, zero-filled erasure, a uniform containing piece for each pairwise sum, sum equality, dimension one and the missing point. | `explicit_family` in [Paper.lean](proof/Paper.lean) |
| Binary addition with carries preserves the start of a common long zero run. The padded blocks give the lower bound `L/(L+2)`. | `sum_hole` in [SemiSum.lean](proof/SemiSum.lean), `clock_dimension` in [SemiDimension.lean](proof/SemiDimension.lean) and its inclusion argument in [SemiQuestion.lean](proof/SemiQuestion.lean) |
| For a compact hereditary forward shift, some finite sum contains one third exactly when some finite sum is the circle. | `third_test` in [SemiCriterion.lean](proof/SemiCriterion.lean) |
| The one-based relation has a free junction digit. There are separate statements for strictly positive inputs and outputs and for the convention that includes zero. | `arxiv_iff_free`, `arxiv_positive_piece`, `arxiv_closed_piece` and `arxiv_conjecture_1_3` in [Yu13.lean](proof/Yu13.lean). The positive-input statement with digit indices expanded is in [Paper.lean](proof/Paper.lean). |
| The v1 existence statement and the zero-filled and halving variants. | [Yu13V1.lean](proof/Yu13V1.lean), [SemiQuestion.lean](proof/SemiQuestion.lean) and [Yu13.lean](proof/Yu13.lean) |

The prior-work deductions in §4 and the comparison with the progression-free pieces in §5 have written proofs. The finite dyadic checks below also reproduce the example from §5.

Eleven supporting modules, including the binary digit estimates and the circle dimension lemma, are shared with Jacob Branch's earlier Lean package for Lindenstrauss–Meiri–Peres Question 4. Their source files match the linked commit byte for byte. [Earlier proof sources](https://github.com/oakplank/lindenstrauss-meiri-peres-question-4/tree/6e382054007b0f4514e020842dcfeb566b64c84c/proof)

## Replay

Install Git, Python 3.11 or later, and [elan](https://github.com/leanprover/elan). From a clone of this repository run

```sh
python check.py
python examples.py
```

On Windows, `py -3` can replace `python`. The first command uses Lake to fetch the pinned dependencies and their cached mathlib objects. It verifies the proof-input hashes and all nine dependency revisions, then compiles every local module in a fresh directory. It requires the named theorem reports and checks the reported axioms against `propext`, `Classical.choice` and `Quot.sound`. The only prebuilt mathematical libraries on the import path are the pinned dependencies. [Input hashes](proof/SHA256SUMS) · [Dependency revisions](proof/lake-manifest.json)

The release replay passed **21 local modules, 12 required declarations and 88 distinct axiom reports**. It used fresh local objects and a revision-checked dependency cache. The finite checks covered 1,593 common zero runs, including 471 after wraparound, all 256 pairs of four-bit inputs for output erasure, and all 256 eighth-level inverse images of a positive dyadic seed.

To reuse a Lake dependency installation with the same pins, run `python check.py --mathlib-project PATH`. Both modes rebuild the local proof objects. The pinned compiler is Lean 4.33.1 and the mathlib revision is `0df444a360eaa60ab8c11dca51a86af692955474`. The examples use only Python's standard library.

To typeset the PDF, run `tectonic paper.tex`. For the release build we used Tectonic 0.17.0 with the environment variable `SOURCE_DATE_EPOCH=1796169600`. Two builds produced the same PDF, with SHA-256 `b2b8753784a6b81d4ab2330b35578355724b7d9c06e1023a7e8e639ef92f47ae`.

Jacob Branch directed the project. OpenAI Codex developed the construction, proofs, Lean code and checks, reviewed the sources, and drafted the paper.
