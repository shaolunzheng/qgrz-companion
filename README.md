# QGrz is not a modal companion of intuitionistic predicate logic

[![Lean](https://github.com/shaolunzheng/qgrz-companion/actions/workflows/lean.yml/badge.svg)](https://github.com/shaolunzheng/qgrz-companion/actions/workflows/lean.yml)

**Shaolun Zheng** · proofs found by Claude (Anthropic)

Gödel showed how to read intuitionistic logic inside classical modal logic, by a translation T that puts boxes into a formula. For propositional logic this works perfectly with Grzegorczyk's logic Grz: a formula is provable intuitionistically exactly when its translation is provable in Grz. Is the same true for logic with quantifiers, with the predicate version QGrz? This was an open question. The answer is no.

**[Read the paper (PDF)](paper/qgrz-companion.pdf)**

> **Status: not peer reviewed.** The proofs were found by Claude (Claude Opus 5.6), an AI model made by Anthropic, in a conversation with Shaolun Zheng, who set the task of solving an open problem and asked for checks of its novelty and of the proof. Claude also wrote the text and the code. No expert has checked the paper yet. Corrections are welcome as [issues](https://github.com/shaolunzheng/qgrz-companion/issues).

## Results

The following formula is not provable in intuitionistic predicate logic QInt, but its translation is provable in QGrz:

```text
Θ = ¬( ¬∀x(Px → Qx) ∧ ¬∀y(∀x(Px → Qx ∨ Py) → Py) )
```

- So QGrz is not a modal companion of QInt, and neither is any stronger logic.
- There is also such a formula with a single predicate letter and two variables. This is optimal, since the translation is faithful for formulas with one variable, by results of Bull, of Esakia, and of Bezhanishvili and Khan.
- No logic between QInt and QLC.CD (linearity and constant domains) has a modal companion that contains QGrz.
- Both formulas hold in all Kripke bundles with a Noetherian base. This gives another proof of a theorem of Rybakov: QInt is not complete with respect to these bundles.

**Why it works.** Let A be the sentence "some x has P but not Q". A model that refutes Θ has to switch A on and off for ever. Intuitionistic logic allows this, but Grzegorczyk's axiom forbids it for every sentence.

**Background.** The question is stated as open in M. Rybakov, [Incompleteness of intuitionistic predicate logic with respect to Kripke bundles over Noetherian frames](https://arxiv.org/abs/2612.45016) (28 December 2026), and in G. Bezhanishvili and L. Carai, [Failure of Esakia's theorem in the monadic setting](https://arxiv.org/abs/2409.05607), Remark 6.6. A proof of the opposite answer was claimed in 1989, but it relied on a translation that is not faithful. Example 6.2 in Rybakov's paper already contains a model of the kind used here. What is new is a formula that forces its behaviour.

## Contents

| Path | What it is |
|---|---|
| [`paper/`](paper) | The paper: LaTeX source and PDF |
| [`lean/`](lean) | Lean 4 proof of all theorems of the paper |
| [`coq/`](coq) | A second formal proof of Theorems 1 and 2, in Coq |
| [`checks/`](checks) | Python programs: explicit proofs, and tests on finite models |

## What was checked

| Part of the paper | Check |
|---|---|
| Theorem 1 (the formula Θ) and Theorem 2 (one predicate letter) | Formal proofs in Lean and in Coq |
| Corollary 3 (logics between QInt and QLC.CD) | Formal proof in Lean |
| Theorem 4 (Kripke bundles) | Formal proof in Lean, and tests on random finite bundles |
| Derivations of T(Θ) and T(Θ₁) in QGrz | Also written out line by line and verified in Python |
| Remark on provability in Peano arithmetic | By hand only |
| Agreement of the formal definitions with the literature | By hand only, by comparison with Rybakov's paper |

## The Lean proof

The main statements are in [`lean/QGrzCompanion/Main.lean`](lean/QGrzCompanion/Main.lean). The definitions to check by eye are in [`Syntax.lean`](lean/QGrzCompanion/Syntax.lean): the formulas, the calculi for QInt, QS4 and QGrz, the translation T, and the two formulas. For Theorem 4 they are in [`Bundles.lean`](lean/QGrzCompanion/Bundles.lean).

As a safeguard against wrong definitions, the project also proves that T maps theorems of QInt to theorems of QS4 ([`Embedding.lean`](lean/QGrzCompanion/Embedding.lean)), that QS4 does not prove the two translations, that QGrz does not prove the translation of P ∨ ¬P ([`Sanity.lean`](lean/QGrzCompanion/Sanity.lean)), and that QInt is sound for Kripke bundles ([`Bundles.lean`](lean/QGrzCompanion/Bundles.lean)).

To check it yourself, [install Lean](https://lean-lang.org/install/) and run:

```sh
cd lean
lake build
lake env lean Check.lean   # shows the statements and the axioms used
```

There are no dependencies, so this takes a few seconds after Lean is installed.

## The Coq proof

The file [`coq/qgrz_companion.v`](coq/qgrz_companion.v) is independent of the Lean proof. It uses named variables and the usual side conditions on substitution, where Lean uses de Bruijn indices, and it needs no axioms at all.

## Other checks

```sh
cd coq && coqc qgrz_companion.v              # Coq 8.18, standard library only
python3 checks/hilbert_proof.py              # Python 3, no packages needed
python3 checks/finite_bundles.py
cd paper && latexmk -pdf qgrz-companion.tex  # rebuilds the PDF
```

## Licence

- Code (everything outside `paper/`): [Apache License 2.0](LICENSE)
- Paper (everything in `paper/`): [Creative Commons Attribution 4.0](paper/LICENSE)

Copyright 2026 Shaolun Zheng.
