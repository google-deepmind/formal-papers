/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Appearances
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Pseudowheels
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Classes
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm186Setup
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm186Claim2
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm186Final

/-!
# 18.6 — assembly

The printed proof is a minimal-counterexample argument:

> *"Proof.  Suppose the theorem is false, and choose a minimal counterexample `F`.  From 18.5
> `|F| ≥ 2`.  (1) … (2) … Thus there is no such `F`.  This proves 18.6."*

so the assembly is exactly: negate the conclusion, take a minimal counterexample
(`Thm186Setup.exists_minCounterexample`), run claim (2) (`Thm186Claim2.claim2`, which itself
runs claim (1)), and hand both to the closing paragraph
(`Thm186Final.final_contradiction`).
-/

@[expose] public section


namespace PaperLib.PerfectGraph.ProofLemmas.Thm186Assembly

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.Appearances PaperLib.PerfectGraph.Types.Appearances.SPGT
open PaperLib.PerfectGraph.Types.Pseudowheels PaperLib.PerfectGraph.Types.Pseudowheels.SPGT
open PaperLib.PerfectGraph.Types.Classes PaperLib.PerfectGraph.Types.Classes.SPGT
open PaperLib.PerfectGraph.ProofLemmas

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] [Fintype V] in
/-- **18.6**, in exactly the shape of
`PaperLib.PerfectGraph.Statements.S18.SPGT.thm_18_6`. -/
theorem thm_18_6_full [Finite V] (G : SimpleGraph V) (hG : InF7 G) (X Y : Set V) (P : List V)
    (p₁ pₙ : V) (hopt : OptimalPseudowheel G X Y P)
    (hhead : P.head? = some p₁) (hlast : P.getLast? = some pₙ)
    (F : Set V) (hF : ∀ f ∈ F, f ∉ X ∪ Y ∧ f ∉ P)
    (hFconn : ConnectedSet G F)
    (hFY : ∀ f ∈ F, ¬ VertexComplete G f Y) :
    ∃ q : List V, IsPathList G q ∧ q <:+: P ∧
      (∀ w ∈ attachments G F {w : V | w ∈ P}, w ∈ q) ∧
      (∀ w ∈ SPGT.interior q, ¬ VertexComplete G w Y) ∧
      ((∃ f ∈ F, VertexComplete G f X) → ({w : V | w ∈ q} = {p₁} ∨ pₙ ∈ q)) := by
  classical
  have := Fintype.ofFinite V
  -- *"Suppose the theorem is false, and choose a minimal counterexample `F`."*
  by_contra hcon
  obtain ⟨F₀, hmin⟩ :=
    Thm186Setup.exists_minCounterexample G X Y P p₁ pₙ F ⟨hF, hFconn, hFY⟩ hcon
  -- *"(2) There do not exist `a, b` … This proves (2)."*
  have h2 := Thm186Claim2.claim2 G hG X Y P p₁ pₙ hopt hhead hlast F₀ hmin
  -- *"Choose `b` … contrary to 2.3.  Thus there is no such `F`.  This proves 18.6."*
  exact Thm186Final.final_contradiction G hG X Y P p₁ pₙ hopt hhead hlast F₀ hmin h2

end PaperLib.PerfectGraph.ProofLemmas.Thm186Assembly
