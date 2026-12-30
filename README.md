# Modal companions of intuitionistic predicate logic

[![Lean](https://github.com/shaolunzheng/qgrz-companion/actions/workflows/lean.yml/badge.svg)](https://github.com/shaolunzheng/qgrz-companion/actions/workflows/lean.yml)

**Shaolun Zheng** · proofs found by Claude (Anthropic)

Gödel showed how to read intuitionistic logic inside classical modal logic, by a translation T that puts boxes into a formula. A modal logic is called a *modal companion* of intuitionistic logic if this works perfectly: a formula is provable intuitionistically exactly when its translation is provable in the modal logic. For propositional logic the companions are known. They are the logics between S4 and Grzegorczyk's logic Grz.

For logic with quantifiers it was an open question whether the predicate version QGrz of Grzegorczyk's logic is a companion. The answer is no. This project proves it, and answers some related questions.

**[Read the paper (PDF)](paper/qgrz-companion.pdf)**

> **Status: not peer reviewed.** The proofs were found by Claude (Claude Opus 5.6), an AI model made by Anthropic, in a conversation with Shaolun Zheng, who set the task of solving an open problem, asked for checks of its novelty and of the proof, and then asked for stronger versions and for solutions of the open questions that were left. Claude also wrote the text and the code. No expert has checked the paper yet. Corrections are welcome as [issues](https://github.com/shaolunzheng/qgrz-companion/issues).

## Results

QInt is intuitionistic predicate logic, and QS4 is the predicate version of S4, which is known to be a modal companion of QInt.

**QGrz is not a modal companion of QInt** (Theorems 1–4). The following formula is not provable in QInt, but its translation is provable in QGrz:

```text
Θ = ¬( ¬∀x(Px → Qx) ∧ ¬∀y(∀x(Px → Qx ∨ Py) → Py) )
```

- There is also such a formula with a single predicate letter and two variables. This is optimal, since the translation is faithful for formulas with one variable, by results of Bull, of Esakia, and of Bezhanishvili and Khan.
- No logic between QInt and QLC.CD (linearity and constant domains) has a modal companion that contains QGrz, or even QS4 with McKinsey's axiom.
- The "or" in these formulas is essential. For formulas without ∨ the translation into QGrz is faithful (Theorem 12).
- Both formulas hold in all Kripke bundles with a Noetherian base. This gives another proof of a theorem of Rybakov: QInt is not complete with respect to these bundles.

**S4 is the only propositional logic that works** (Theorem 5). If the predicate version of a propositional modal logic is a modal companion of QInt, then it is QS4.

**But QS4 is not the only companion** (Theorems 6 and 7). The logic QLKur, which is QS4 with the axiom □∀x◇□φ → ◇∀xφ, is a modal companion of QInt. With blocks of n quantifiers in place of ∀x we get an infinite chain of stronger and stronger companions.

**There is no greatest companion** (Theorems 10 and 11). In the propositional case Grz is the greatest modal companion. QInt has no greatest one, and it has as many maximal ones as there are real numbers. The reason is that a modal formula can define the natural numbers in a suitable model. So a greatest companion would allow us to define truth in arithmetic, which is impossible by Tarski's theorem.

**Formulas with one variable** (Theorems 8 and 9). Here the logics are called MIPC and MGrz. There are infinitely many maximal modal companions of MIPC, and MGrz is not one of them.

**Why it works.** Let A be the sentence "some x has P but not Q". A model that refutes Θ has to switch A on and off for ever. Intuitionistic logic allows this, but Grzegorczyk's axiom forbids it for every sentence. With more letters one can force much more complicated behaviour in this way. This gives Theorem 5.

**Background.** The question about QGrz is stated as open in M. Rybakov, [Incompleteness of intuitionistic predicate logic with respect to Kripke bundles over Noetherian frames](https://arxiv.org/abs/2612.45016) (28 December 2026), and in G. Bezhanishvili and L. Carai, [Failure of Esakia's theorem in the monadic setting](https://arxiv.org/abs/2409.05607), Remark 6.6. A proof of the opposite answer was claimed in 1989, but it relied on a translation that is not faithful. Example 6.2 in Rybakov's paper already contains a model of the kind used here. What is new is a formula that forces its behaviour.

The questions about QLKur, about MGrz and about the number of maximal companions are from the paper of Bezhanishvili and Carai (Remarks 6.6 and 5.11). The last one is answered only in part: the number is infinite, but we do not know whether it is countable. This and two other open questions are listed at the end of the paper.

## Contents

| Path | What it is |
|---|---|
| [`paper/`](paper) | The paper: LaTeX source and PDF |
| [`lean/`](lean) | Lean 4 proof of the theorems of the paper |
| [`coq/`](coq) | A second formal proof of Theorems 1 and 2, in Coq |
| [`checks/`](checks) | Python programs: explicit proofs, and tests on finite models |

## What was checked

| Part of the paper | Check |
|---|---|
| Theorem 1 (the formula Θ) and Theorem 2 (one predicate letter) | Formal proofs in Lean and in Coq |
| Corollary 3 (logics between QInt and QLC.CD) | Formal proof in Lean |
| Theorem 4 (Kripke bundles) | Formal proof in Lean, and tests on random finite bundles |
| Theorem 5 (only S4), Theorems 6 and 7 (QLKur and the chain) | Formal proofs in Lean |
| Theorems 8 and 9 (formulas with one variable) | Formal proofs in Lean that use two known facts about MGrz, see below, and tests on random finite frames |
| Theorem 10 (no greatest companion) | Formal proof in Lean, except for the last step, which uses Tarski's theorem, see below |
| Theorem 11 (the number of maximal companions) | By hand only |
| Theorem 12 (formulas without "or") | Formal proof in Lean |
| Derivations of T(Θ) and T(Θ₁) in QGrz | Also written out line by line and verified in Python |
| Remarks on provability in Peano arithmetic, and on Θ₁ and McKinsey's axiom | By hand only |
| Agreement of the formal definitions with the literature | By hand only, by comparison with Rybakov's paper |

## The Lean proof

The main statements are in [`Main.lean`](lean/QGrzCompanion/Main.lean), and those about formulas with one variable are in [`Monadic.lean`](lean/QGrzCompanion/Monadic.lean) and [`Many.lean`](lean/QGrzCompanion/Many.lean). These are the definitions to check by eye:

| File | Definitions |
|---|---|
| [`Syntax.lean`](lean/QGrzCompanion/Syntax.lean) | The formulas, the calculi for QInt, QS4 and QGrz, the translation T, and the formulas Θ and Θ₁ |
| [`Bundles.lean`](lean/QGrzCompanion/Bundles.lean) | Kripke bundles (Theorem 4) |
| [`Propositional.lean`](lean/QGrzCompanion/Propositional.lean), [`Only.lean`](lean/QGrzCompanion/Only.lean) | S4, and the predicate version `QExt` of a propositional logic (Theorem 5) |
| [`Canonical.lean`](lean/QGrzCompanion/Canonical.lean), [`Chain.lean`](lean/QGrzCompanion/Chain.lean) | The logics `QLKur` and `QLKurN n` (Theorems 6 and 7) |
| [`Monadic.lean`](lean/QGrzCompanion/Monadic.lean), [`Many.lean`](lean/QGrzCompanion/Many.lean) | Formulas with one variable, their frames, and maximal modal companions (Theorems 8 and 9) |
| [`Arithmetic.lean`](lean/QGrzCompanion/Arithmetic.lean) | Modal logics that are closed under substitution (`PLogic`, `Gen`, `Greatest`), sentences of arithmetic (`AFml`), and the formula `enc` (Theorem 10) |
| [`NoOr.lean`](lean/QGrzCompanion/NoOr.lean) | Formulas without ∨ (`OrFree`, Theorem 12) |

Theorems 8 and 9 are proved for the logic `L0` of all finite partially ordered frames. Two facts from the literature are used to read them as statements about MGrz and MIPC, and they are not formalized: `L0` is MGrz (the finite model property, Bezhanishvili and Khan), and MGrz is a modal companion of MIPC (Esakia).

For Theorem 10 the Lean proof shows: if QInt has a greatest modal companion, then a sentence s of arithmetic is true if and only if QS4 with the axiom `enc s` is a modal companion of QInt. The second condition can be expressed in arithmetic, because provability in a calculus is recursively enumerable. This contradicts Tarski's theorem on the undefinability of truth. This last step is not formalized.

As a safeguard against wrong definitions, the project also proves that T maps theorems of QInt to theorems of QS4 ([`Embedding.lean`](lean/QGrzCompanion/Embedding.lean)), that QS4 does not prove the two translations, that QGrz does not prove the translation of P ∨ ¬P ([`Sanity.lean`](lean/QGrzCompanion/Sanity.lean)), and that QInt is sound for Kripke bundles ([`Bundles.lean`](lean/QGrzCompanion/Bundles.lean)).

To check it yourself, [install Lean](https://lean-lang.org/install/) and run:

```sh
cd lean
lake build
lake env lean Check.lean   # shows the statements and the axioms used
```

There are no dependencies, so this takes less than a minute after Lean is installed.

## The Coq proof

The file [`coq/qgrz_companion.v`](coq/qgrz_companion.v) is independent of the Lean proof. It uses named variables and the usual side conditions on substitution, where Lean uses de Bruijn indices, and it needs no axioms at all.

## Other checks

```sh
cd coq && coqc qgrz_companion.v              # Coq 8.18, standard library only
python3 checks/hilbert_proof.py              # Python 3, no packages needed
python3 checks/finite_bundles.py
python3 checks/monadic_frames.py
cd paper && latexmk -pdf qgrz-companion.tex  # rebuilds the PDF
```

## Licence

- Code (everything outside `paper/`): [Apache License 2.0](LICENSE)
- Paper (everything in `paper/`): [Creative Commons Attribution 4.0](paper/LICENSE)

Copyright 2026 Shaolun Zheng.
