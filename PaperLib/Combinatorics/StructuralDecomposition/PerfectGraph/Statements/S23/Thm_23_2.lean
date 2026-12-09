/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Core
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.BasicClasses
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Decompositions
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.SkewTools
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Wheels
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.WheelSystems
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.Classes
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.Types.LongOddPrism
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.KiteTailBasics
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.OptimalWheelChoice
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm232Configuration
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm232PathT
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm232NoDoubleNeighbour
public import PaperLib.Combinatorics.StructuralDecomposition.PerfectGraph.ProofLemmas.Thm232Endgame

@[expose] public section


namespace PaperLib.PerfectGraph.Statements.S23

open PaperLib.PerfectGraph.Types.Core PaperLib.PerfectGraph.Types.Core.SPGT
open PaperLib.PerfectGraph.Types.BasicClasses PaperLib.PerfectGraph.Types.BasicClasses.SPGT
open PaperLib.PerfectGraph.Types.Decompositions PaperLib.PerfectGraph.Types.Decompositions.SPGT
open PaperLib.PerfectGraph.Types.SkewTools PaperLib.PerfectGraph.Types.SkewTools.SPGT
open PaperLib.PerfectGraph.Types.Wheels PaperLib.PerfectGraph.Types.Wheels.SPGT
open PaperLib.PerfectGraph.Types.WheelSystems PaperLib.PerfectGraph.Types.WheelSystems.SPGT
open PaperLib.PerfectGraph.Types.Classes PaperLib.PerfectGraph.Types.Classes.SPGT
open PaperLib.PerfectGraph.Types.LongOddPrism PaperLib.PerfectGraph.Types.LongOddPrism.SPGT

namespace SPGT

variable {V : Type*} [Fintype V] [DecidableEq V]


omit [DecidableEq V] [Fintype V] in
theorem thm_23_2 [Finite V] (G : SimpleGraph V) (hG : InF8 G)
    (hbsp : ¬ AdmitsBalancedSkewPartition G) :
    ¬ ∃ (C : List V) (Y : Set V), IsWheel G C Y := by
  classical
  have := Fintype.ofFinite V
  intro hex
  -- "Suppose there is a wheel in `G`, and choose an optimal wheel `(C,Y)` such that `C`
  -- contains as few `Y`-complete edges as possible."
  obtain ⟨C, Y, hopt, hmin⟩ :=
    _root_.PaperLib.PerfectGraph.ProofLemmas.OptimalWheelChoice.exists_optimal_wheel G hex
  -- (1) and the configuration `x₀, z, x₁, c₁, c₂, c₃`.
  obtain ⟨x₀, z, x₁, c₁, c₂, c₃, k, d, hd2, hdn, hpre1, hpre2,
    ⟨hx₀C, hzC, hx₁C, hc₁C, hc₂C, hc₃C⟩,
    ⟨h0Y, hzY, h1Y, hc1Y, hc2Y, hc3Y⟩, hnb, hnbc, hxc, hcx, hdist, hedge, hexh⟩ :=
    _root_.PaperLib.PerfectGraph.ProofLemmas.Thm232Configuration.exists_configuration G hG hbsp C Y
        hopt
      hmin
  -- "Since `G` does not admit a skew partition, there is a path `T` of `G \ {x₀,x₁}` from `z`
  -- to `A₀` … Let `y` be the neighbour of `z` in `T`."
  obtain ⟨T, R, y, w, hTeq, hpath, hwC, hwz, hw0, hw1, havoid, hint⟩ :=
    _root_.PaperLib.PerfectGraph.ProofLemmas.Thm232PathT.exists_clean_path G hG hbsp C Y hopt hmin
      z x₀ x₁ hzC hnb h0Y hzY h1Y
  -- (2) "`y` is not adjacent to both `x₀`, `x₁`."
  have h2 : ¬ (G.Adj y x₀ ∧ G.Adj y x₁) :=
    _root_.PaperLib.PerfectGraph.ProofLemmas.Thm232NoDoubleNeighbour.not_adj_both G hG hbsp C Y hopt
      z x₀ x₁ y T R hzC hnb h0Y hzY h1Y hedge hTeq havoid ⟨w, hpath, hwC, hwz, hw0, hw1⟩ hint
  -- (3), (4), (5) and the closing paragraph.
  exact _root_.PaperLib.PerfectGraph.ProofLemmas.Thm232Endgame.no_wheel_contradiction G hG hbsp C Y
      hopt
    hmin x₀ z x₁ c₁ c₂ c₃ k d hd2 hdn hpre1 hpre2 h0Y hzY h1Y hc1Y hc2Y hc3Y hnb hnbc hexh
    T R y w hTeq hpath hwC hwz hw0 hw1 havoid hint h2


end SPGT

end PaperLib.PerfectGraph.Statements.S23
