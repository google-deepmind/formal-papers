module

public import PaperLib.Combinatorics.ExtremalGraphTheory.Andrasfai.Basic
public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import Mathlib.Analysis.Complex.Exponential

import Mathlib.Data.Nat.Choose.Bounds

/-!
# Off-Diagonal Multicolor Ramsey Numbers, Uniform Blowups, and Binomial Fiber Bounds

This module develops off-diagonal multicolor repeated-target and graph-clique Ramsey numbers
(`PaperLib.SimpleGraph.multicolorRepeatedTarget`,
`PaperLib.SimpleGraph.multicolorRepeatedRamsey`,
`PaperLib.SimpleGraph.multicolorGraphCliqueRamsey`), their threshold and strict lower-bound
characterizations, boundary and two-color evaluations, target and color monotonicity, and exact
single-edge evaluations; uniform $r$-blowups `PaperLib.SimpleGraph.uniformBlowup`
(`F.comap Prod.fst`), their structural isomorphisms, chromatic-number invariance, and extended
odd-girth invariance together with the $K_3[2]$ $C_5$-containment sharpness witness; and
independent-set fiber counting and elementary falling-factorial/exponential binomial bounds for
uniform blowups, all proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `PaperLib.SimpleGraph.multicolorRepeatedTarget`,
  `PaperLib.SimpleGraph.multicolorRepeatedTargetLastIso`,
  `PaperLib.SimpleGraph.multicolorRepeatedTargetCastSuccIso`: off-diagonal $(k + 1)$-color target
  family assigning `H` to the first `k` colors and `G₀` to the final color.
- `PaperLib.SimpleGraph.multicolorRepeatedRamsey`,
  `PaperLib.SimpleGraph.multicolorGraphCliqueRamsey`: multicolor repeated-target and graph-clique
  Ramsey numbers $R_k(H; G_0)$ and $R_k(H; K_m)$.
- `PaperLib.SimpleGraph.uniformBlowup`, `PaperLib.SimpleGraph.uniformBlowupOneIso`,
  `PaperLib.SimpleGraph.uniformBlowupAssocIso`, `PaperLib.SimpleGraph.Iso.uniformBlowupIso`,
  `PaperLib.SimpleGraph.uniformBlowupEmbedding`: uniform $r$-blowups, structural functoriality,
  and induced embedding for $1 \le r$.

## Main results

- `PaperLib.SimpleGraph.isEdgeRamsey_multicolorRepeatedTarget_iff`,
  `PaperLib.SimpleGraph.multicolorRepeatedRamsey_le_iff`,
  `PaperLib.SimpleGraph.lt_multicolorRepeatedRamsey_iff`,
  `PaperLib.SimpleGraph.multicolorGraphCliqueRamsey_le_iff`,
  `PaperLib.SimpleGraph.lt_multicolorGraphCliqueRamsey_iff`: arrowing, threshold, and strict
  lower-bound equivalences.
- `PaperLib.SimpleGraph.multicolorGraphCliqueRamsey_zero_left`,
  `PaperLib.SimpleGraph.multicolorGraphCliqueRamsey_zero_right`,
  `PaperLib.SimpleGraph.multicolorGraphCliqueRamsey_one_right`,
  `PaperLib.SimpleGraph.multicolorRepeatedRamsey_one_eq_edgeRamseyNumber₂`,
  `PaperLib.SimpleGraph.multicolorGraphCliqueRamsey_one_eq_edgeRamseyNumber₂`,
  `PaperLib.SimpleGraph.multicolorGraphCliqueRamsey_top_fin_two`: boundary, two-color
  (`SimpleGraph.edgeRamseyNumber₂`), and single-edge evaluations.
- `PaperLib.SimpleGraph.multicolorRepeatedRamsey_mono`,
  `PaperLib.SimpleGraph.multicolorGraphCliqueRamsey_mono_left`,
  `PaperLib.SimpleGraph.multicolorGraphCliqueRamsey_mono_right`,
  `PaperLib.SimpleGraph.multicolorRepeatedRamsey_mono_colors`,
  `PaperLib.SimpleGraph.multicolorGraphCliqueRamsey_mono_colors`: target, clique-size, and color
  monotonicity.
- `PaperLib.SimpleGraph.isBlowupOf_uniformBlowup`, `PaperLib.SimpleGraph.isBlowup_uniformBlowup`,
  `PaperLib.SimpleGraph.colorable_uniformBlowup_iff`,
  `PaperLib.SimpleGraph.chromaticNumber_uniformBlowup`: blow-up structure and chromatic invariance.
- `PaperLib.SimpleGraph.IsBlowupOf.le_eoddGirth`, `PaperLib.SimpleGraph.IsBlowup.le_eoddGirth`,
  `PaperLib.SimpleGraph.le_eoddGirth_uniformBlowup`,
  `PaperLib.SimpleGraph.eoddGirth_uniformBlowup_of_one_le`,
  `PaperLib.SimpleGraph.not_cycleGraph_isContained_uniformBlowup_of_eoddGirth_ge`,
  `PaperLib.SimpleGraph.not_cycleGraph_five_isContained_top_fin_three`,
  `PaperLib.SimpleGraph.cycleGraph_five_isContained_uniformBlowup_top_fin_three_two`: odd-girth
  lower bound for general blow-ups, invariance for positive uniform blow-ups, odd-cycle
  (`SimpleGraph.cycleGraph`) exclusion, and $K_3[2]$ sharpness counterexample.
- `PaperLib.SimpleGraph.ncard_isIndepSet_uniformBlowup_le`,
  `PaperLib.SimpleGraph.card_filter_isIndepSet_uniformBlowup_le`,
  `PaperLib.SimpleGraph.pow_mul_choose_le_pow_mul_choose`,
  `PaperLib.SimpleGraph.cast_choose_mul_le_div_pow_mul_choose`,
  `PaperLib.SimpleGraph.cast_choose_le_exp_mul_div_pow`: independent-set fiber counting in
  uniform blowups and binomial ratio and exponential upper bounds.

## References

* N. Alon and V. Rödl, *Sharp Bounds For Some Multicolor Ramsey Numbers*, Combinatorica (2005),
  `doi:10.1007/s00493-005-0011-9`.
* N. Alon and J. H. Spencer, *The Probabilistic Method*, Wiley (2008),
  `doi:10.1002/9780470277331`.
* B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics **184**, Springer, New York,
  1998, `doi:10.1007/978-1-4612-0619-4`.
* F. Lazebnik, V. A. Ustimenko, and A. J. Woldar, *A new series of dense graphs of high girth*,
  Bull. Amer. Math. Soc. (1995), `doi:10.1090/s0273-0979-1995-00569-0`.
* D. Mubayi and J. Verstraëte, *A note on pseudorandom Ramsey graphs*, J. Eur. Math. Soc. (2023),
  `doi:10.4171/jems/1359`.
* Zixiang Xu, Gennian Ge, *A note on multicolor Ramsey number of small odd cycles versus a large
  clique*, arXiv:2110.09799 (2021) (source licensed under CC BY 4.0).

## Tags

Ramsey number, multicolor Ramsey, uniform blowup, odd girth, independent set, binomial bound
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

universe u v

/-! ### 1. Off-Diagonal Multicolor Repeated-Target and Graph–Clique Ramsey Numbers -/

section MulticolorRamsey

private def topUliftIso (m : ℕ) :
    (⊤ : SimpleGraph (ULift.{u} (Fin m))) ≃g (⊤ : SimpleGraph (Fin m)) where
  toEquiv := Equiv.ulift
  map_rel_iff' := Equiv.ulift.injective.ne_iff

/-- The `(k + 1)`-color target graph family assigning `H` to each color `i.castSucc` (`i : Fin k`)
and `G₀` to the final color `Fin.last k`. -/
def multicolorRepeatedTarget {W U : Type u} (H : SimpleGraph W) (G₀ : SimpleGraph U) (k : ℕ) :
    ∀ i : Fin (k + 1),
      SimpleGraph (Fin.lastCases (motive := fun _ ↦ Type u) U (fun _ ↦ W) i) :=
  Fin.lastCases
    (Fin.lastCases_last (motive := fun _ ↦ Type u) (last := U) (cast := fun _ ↦ W) |>.symm ▸ G₀)
    (fun i ↦ Fin.lastCases_castSucc (motive := fun _ ↦ Type u)
      (last := U) (cast := fun _ ↦ W) i |>.symm ▸ H)

/-- Definitional unfolding of `PaperLib.SimpleGraph.multicolorRepeatedTarget`. -/
lemma multicolorRepeatedTarget_def {W U : Type u} (H : SimpleGraph W) (G₀ : SimpleGraph U)
    (k : ℕ) :
    multicolorRepeatedTarget H G₀ k =
      Fin.lastCases
        (Fin.lastCases_last (motive := fun _ ↦ Type u)
          (last := U) (cast := fun _ ↦ W) |>.symm ▸ G₀)
        (fun i ↦ Fin.lastCases_castSucc (motive := fun _ ↦ Type u)
          (last := U) (cast := fun _ ↦ W) i |>.symm ▸ H) := by
  rfl

/-- Canonical isomorphism identifying `multicolorRepeatedTarget H G₀ k (Fin.last k)` with `G₀`. -/
def multicolorRepeatedTargetLastIso {W U : Type u} (H : SimpleGraph W) (G₀ : SimpleGraph U)
    (k : ℕ) :
    multicolorRepeatedTarget H G₀ k (Fin.last k) ≃g G₀ where
  toEquiv := Equiv.cast
    (Fin.lastCases_last (motive := fun _ ↦ Type u) (last := U) (cast := fun _ ↦ W))
  map_rel_iff' {a b} := by
    have hG : multicolorRepeatedTarget H G₀ k (Fin.last k) =
        (Fin.lastCases_last (motive := fun _ ↦ Type u)
          (last := U) (cast := fun _ ↦ W)).symm ▸ G₀ :=
      Fin.lastCases_last
    have hcast : ∀ {X Y : Type u} (h : X = Y) (T : SimpleGraph Y) (x y : X),
        T.Adj (Equiv.cast h x) (Equiv.cast h y) ↔ (h.symm ▸ T).Adj x y := by
      intro X Y h T x y
      cases h
      rfl
    rw [hG]
    exact hcast _ G₀ a b

/-- Canonical isomorphism identifying `multicolorRepeatedTarget H G₀ k i.castSucc` with `H`. -/
def multicolorRepeatedTargetCastSuccIso {W U : Type u} (H : SimpleGraph W) (G₀ : SimpleGraph U)
    (k : ℕ) (i : Fin k) :
    multicolorRepeatedTarget H G₀ k i.castSucc ≃g H where
  toEquiv := Equiv.cast
    (Fin.lastCases_castSucc (motive := fun _ ↦ Type u) (last := U) (cast := fun _ ↦ W) i)
  map_rel_iff' {a b} := by
    have hG : multicolorRepeatedTarget H G₀ k i.castSucc =
        (Fin.lastCases_castSucc (motive := fun _ ↦ Type u)
          (last := U) (cast := fun _ ↦ W) i).symm ▸ H :=
      Fin.lastCases_castSucc i
    have hcast : ∀ {X Y : Type u} (h : X = Y) (T : SimpleGraph Y) (x y : X),
        T.Adj (Equiv.cast h x) (Equiv.cast h y) ↔ (h.symm ▸ T).Adj x y := by
      intro X Y h T x y
      cases h
      rfl
    rw [hG]
    exact hcast _ H a b

@[simp, grind =]
lemma multicolorRepeatedTarget_last_isContained_iff {V : Type*} {W U : Type u}
    {Γ : SimpleGraph V} {H : SimpleGraph W} {G₀ : SimpleGraph U} {k : ℕ} :
    multicolorRepeatedTarget H G₀ k (Fin.last k) ⊑ Γ ↔ G₀ ⊑ Γ :=
  ⟨(multicolorRepeatedTargetLastIso H G₀ k).isContained'.trans,
    (multicolorRepeatedTargetLastIso H G₀ k).isContained.trans⟩

@[simp, grind =]
lemma multicolorRepeatedTarget_castSucc_isContained_iff {V : Type*} {W U : Type u}
    {Γ : SimpleGraph V} {H : SimpleGraph W} {G₀ : SimpleGraph U} {k : ℕ} (i : Fin k) :
    multicolorRepeatedTarget H G₀ k i.castSucc ⊑ Γ ↔ H ⊑ Γ :=
  ⟨(multicolorRepeatedTargetCastSuccIso H G₀ k i).isContained'.trans,
    (multicolorRepeatedTargetCastSuccIso H G₀ k i).isContained.trans⟩

/-- Characterization of `IsEdgeRamsey` for `multicolorRepeatedTarget H G₀ k`: every
`Fin (k + 1)`-edge-labeling of `Γ` admits a copy of `H` in one of the first `k` colors
`i.castSucc` or a copy of `G₀` in color `Fin.last k`. -/
@[grind =]
theorem isEdgeRamsey_multicolorRepeatedTarget_iff {V : Type*} {W U : Type u}
    {Γ : SimpleGraph V} {H : SimpleGraph W} {G₀ : SimpleGraph U} {k : ℕ} :
    Γ.IsEdgeRamsey (multicolorRepeatedTarget H G₀ k) ↔
      ∀ C : Γ.EdgeLabeling (Fin (k + 1)),
        (∃ i : Fin k, H ⊑ C.labelGraph i.castSucc) ∨ G₀ ⊑ C.labelGraph (Fin.last k) := by
  rw [isEdgeRamsey_iff]
  refine forall_congr' fun C ↦ ⟨?_, ?_⟩
  · rintro ⟨j, hj⟩
    refine j.lastCases (fun hlast ↦ Or.inr ?_) (fun i hi ↦ Or.inl ⟨i, ?_⟩) hj
    · exact multicolorRepeatedTarget_last_isContained_iff.mp hlast
    · exact multicolorRepeatedTarget_castSucc_isContained_iff i |>.mp hi
  · rintro (⟨i, hi⟩ | hlast)
    · exact ⟨i.castSucc, (multicolorRepeatedTarget_castSucc_isContained_iff i).mpr hi⟩
    · exact ⟨Fin.last k, multicolorRepeatedTarget_last_isContained_iff.mpr hlast⟩

/-- The multicolor repeated-target Ramsey number $R_k(H; G_0)$, defined as the graph edge-Ramsey
number of `multicolorRepeatedTarget H G₀ k`. -/
noncomputable def multicolorRepeatedRamsey {W U : Type u} (H : SimpleGraph W)
    (G₀ : SimpleGraph U) (k : ℕ) : ℕ :=
  edgeRamseyNumber (multicolorRepeatedTarget H G₀ k)

/-- Definitional unfolding of `PaperLib.SimpleGraph.multicolorRepeatedRamsey`. -/
lemma multicolorRepeatedRamsey_def {W U : Type u} (H : SimpleGraph W) (G₀ : SimpleGraph U)
    (k : ℕ) :
    multicolorRepeatedRamsey H G₀ k = edgeRamseyNumber (multicolorRepeatedTarget H G₀ k) := by
  rfl

/-- The universe-polymorphic multicolor graph–clique Ramsey number $R_k(H; K_m)$, specializing
`multicolorRepeatedRamsey` to the complete graph on `ULift.{u} (Fin m)`. -/
noncomputable def multicolorGraphCliqueRamsey {W : Type u} (H : SimpleGraph W) (k m : ℕ) : ℕ :=
  multicolorRepeatedRamsey H (⊤ : SimpleGraph (ULift.{u} (Fin m))) k

/-- Definitional unfolding of `PaperLib.SimpleGraph.multicolorGraphCliqueRamsey`. -/
lemma multicolorGraphCliqueRamsey_def {W : Type u} (H : SimpleGraph W) (k m : ℕ) :
    multicolorGraphCliqueRamsey H k m =
      multicolorRepeatedRamsey H (⊤ : SimpleGraph (ULift.{u} (Fin m))) k := by
  rfl

/-- At `Type 0`, `multicolorGraphCliqueRamsey H k m` coincides with
`multicolorRepeatedRamsey H (⊤ : SimpleGraph (Fin m)) k`. -/
theorem multicolorGraphCliqueRamsey_eq_multicolorRepeatedRamsey {W : Type} (H : SimpleGraph W)
    (k m : ℕ) :
    multicolorGraphCliqueRamsey H k m =
      multicolorRepeatedRamsey H (⊤ : SimpleGraph (Fin m)) k := by
  rw [multicolorGraphCliqueRamsey_def, multicolorRepeatedRamsey_def, multicolorRepeatedRamsey_def,
    edgeRamseyNumber_def, edgeRamseyNumber_def]
  congr 1
  ext N
  simp only [Set.mem_ofPred_eq, isEdgeRamsey_multicolorRepeatedTarget_iff]
  refine forall_congr' fun C ↦ or_congr Iff.rfl ?_
  exact ⟨(topUliftIso.{0} m).isContained'.trans, (topUliftIso.{0} m).isContained.trans⟩

private lemma finite_lastCases {W U : Type u} [Finite W] [Finite U] (k : ℕ) :
    ∀ i : Fin (k + 1), Finite (Fin.lastCases (motive := fun _ ↦ Type u) U (fun _ ↦ W) i) := by
  intro i
  refine i.lastCases ?_ (fun j ↦ ?_)
  · rw [Fin.lastCases_last]
    infer_instance
  · rw [Fin.lastCases_castSucc]
    infer_instance

/-- Threshold characterization of `multicolorRepeatedRamsey`: for finite `W` and `U`,
`multicolorRepeatedRamsey H G₀ k ≤ N` iff every `Fin (k + 1)`-edge-labeling of `K_N` contains a
monochromatic copy of `H` in one of the first `k` colors or a copy of `G₀` in color `Fin.last k`. -/
@[grind =]
theorem multicolorRepeatedRamsey_le_iff {W U : Type u} [Finite W] [Finite U]
    {H : SimpleGraph W} {G₀ : SimpleGraph U} {k N : ℕ} :
    multicolorRepeatedRamsey H G₀ k ≤ N ↔
      ∀ C : (⊤ : SimpleGraph (Fin N)).EdgeLabeling (Fin (k + 1)),
        (∃ i : Fin k, H ⊑ C.labelGraph i.castSucc) ∨ G₀ ⊑ C.labelGraph (Fin.last k) := by
  have hfin := finite_lastCases (W := W) (U := U) k
  rw [multicolorRepeatedRamsey_def, edgeRamseyNumber_le_iff,
    isEdgeRamsey_multicolorRepeatedTarget_iff]

/-- Strict lower-bound characterization of `multicolorRepeatedRamsey`: for finite `W` and `U`,
`N < multicolorRepeatedRamsey H G₀ k` iff `K_N` admits a `Fin (k + 1)`-edge-labeling avoiding `H`
in each of the first `k` colors and avoiding `G₀` in color `Fin.last k`. -/
theorem lt_multicolorRepeatedRamsey_iff {W U : Type u} [Finite W] [Finite U]
    {H : SimpleGraph W} {G₀ : SimpleGraph U} {k N : ℕ} :
    N < multicolorRepeatedRamsey H G₀ k ↔
      ∃ C : (⊤ : SimpleGraph (Fin N)).EdgeLabeling (Fin (k + 1)),
        (∀ i : Fin k, ¬ (H ⊑ C.labelGraph i.castSucc)) ∧
          ¬ (G₀ ⊑ C.labelGraph (Fin.last k)) := by
  rw [← not_le, multicolorRepeatedRamsey_le_iff]
  push Not
  rfl

/-- Threshold characterization of `multicolorGraphCliqueRamsey`: for finite `W`,
`multicolorGraphCliqueRamsey H k m ≤ N` iff every `Fin (k + 1)`-edge-labeling of `K_N` contains a
monochromatic copy of `H` in one of the first `k` colors or an `m`-clique in color `Fin.last k`. -/
@[grind =]
theorem multicolorGraphCliqueRamsey_le_iff {W : Type u} [Finite W]
    {H : SimpleGraph W} {k m N : ℕ} :
    multicolorGraphCliqueRamsey H k m ≤ N ↔
      ∀ C : (⊤ : SimpleGraph (Fin N)).EdgeLabeling (Fin (k + 1)),
        (∃ i : Fin k, H ⊑ C.labelGraph i.castSucc) ∨
          (⊤ : SimpleGraph (Fin m)) ⊑ C.labelGraph (Fin.last k) := by
  rw [multicolorGraphCliqueRamsey_def, multicolorRepeatedRamsey_le_iff]
  refine forall_congr' fun C ↦ or_congr Iff.rfl ?_
  exact ⟨(topUliftIso.{u} m).isContained'.trans, (topUliftIso.{u} m).isContained.trans⟩

/-- Strict lower-bound characterization of `multicolorGraphCliqueRamsey`: for finite `W`,
`N < multicolorGraphCliqueRamsey H k m` iff `K_N` admits a `Fin (k + 1)`-edge-labeling avoiding `H`
in each of the first `k` colors and avoiding `K_m` in color `Fin.last k`. -/
theorem lt_multicolorGraphCliqueRamsey_iff {W : Type u} [Finite W]
    {H : SimpleGraph W} {k m N : ℕ} :
    N < multicolorGraphCliqueRamsey H k m ↔
      ∃ C : (⊤ : SimpleGraph (Fin N)).EdgeLabeling (Fin (k + 1)),
        (∀ i : Fin k, ¬ (H ⊑ C.labelGraph i.castSucc)) ∧
          ¬ ((⊤ : SimpleGraph (Fin m)) ⊑ C.labelGraph (Fin.last k)) := by
  rw [← not_le, multicolorGraphCliqueRamsey_le_iff]
  push Not
  rfl

/-- Boundary evaluation at `k = 0`: `R_0(H; K_m) = m`. -/
@[simp]
theorem multicolorGraphCliqueRamsey_zero_left {W : Type u} (H : SimpleGraph W) (m : ℕ) :
    multicolorGraphCliqueRamsey H 0 m = m := by
  rw [multicolorGraphCliqueRamsey_def, multicolorRepeatedRamsey_def, edgeRamseyNumber_def]
  have hset :
      {N : ℕ | (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey
        (multicolorRepeatedTarget H (⊤ : SimpleGraph (ULift.{u} (Fin m))) 0)} =
        {N : ℕ | m ≤ N} := by
    ext N
    simp only [Set.mem_ofPred_eq, isEdgeRamsey_multicolorRepeatedTarget_iff]
    constructor
    · intro h
      let C₀ : (⊤ : SimpleGraph (Fin N)).EdgeLabeling (Fin 1) := fun _ ↦ 0
      rcases h C₀ with ⟨i, _⟩ | hlast
      · exact i.elim0
      · have hfin : (⊤ : SimpleGraph (Fin m)) ⊑ C₀.labelGraph (Fin.last 0) :=
          (topUliftIso.{u} m).isContained'.trans hlast
        obtain ⟨f⟩ := hfin.mono_right C₀.labelGraph_le
        simpa using Fintype.card_le_of_injective f f.injective
    · intro hm C
      refine Or.inr ((topUliftIso.{u} m).isContained.trans ?_)
      have hsub : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      have hlg : C.labelGraph (Fin.last 0) = ⊤ := by
        ext x y
        rw [EdgeLabeling.labelGraph_adj]
        exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, hsub.elim _ _⟩⟩
      rw [hlg, isContained_top_iff]
      exact ⟨Fin.castLEEmb hm⟩
  rw [hset]
  have hm_mem : m ∈ {N : ℕ | m ≤ N} := by simp
  exact le_antisymm (Nat.sInf_le hm_mem) (Nat.sInf_mem (s := {N : ℕ | m ≤ N}) ⟨m, hm_mem⟩)

/-- Boundary evaluation at `m = 0`: `R_k(H; K_0) = 0`. -/
@[simp]
theorem multicolorGraphCliqueRamsey_zero_right {W : Type u} (H : SimpleGraph W) (k : ℕ) :
    multicolorGraphCliqueRamsey H k 0 = 0 := by
  rw [multicolorGraphCliqueRamsey_def, multicolorRepeatedRamsey_def, edgeRamseyNumber_def]
  refine Nat.le_zero.mp (Nat.sInf_le ?_)
  rw [Set.mem_ofPred_eq, isEdgeRamsey_multicolorRepeatedTarget_iff]
  intro C
  refine Or.inr ((topUliftIso.{u} 0).isContained.trans ?_)
  exact ⟨⟨⟨Fin.elim0, fun {x} ↦ x.elim0⟩, fun x ↦ x.elim0⟩⟩

/-- Boundary evaluation at `m = 1` for nonempty `W`: `R_k(H; K_1) = 1`. -/
@[simp]
theorem multicolorGraphCliqueRamsey_one_right {W : Type u} [Nonempty W] (H : SimpleGraph W)
    (k : ℕ) :
    multicolorGraphCliqueRamsey H k 1 = 1 := by
  rw [multicolorGraphCliqueRamsey_def, multicolorRepeatedRamsey_def, edgeRamseyNumber_def]
  have h1 :
      1 ∈ {N : ℕ | (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey
        (multicolorRepeatedTarget H (⊤ : SimpleGraph (ULift.{u} (Fin 1))) k)} := by
    rw [Set.mem_ofPred_eq, isEdgeRamsey_multicolorRepeatedTarget_iff]
    intro C
    refine Or.inr ((topUliftIso.{u} 1).isContained.trans ?_)
    exact ⟨⟨⟨id, fun {x y} hxy ↦ False.elim (hxy (Subsingleton.elim x y))⟩,
      Function.injective_id⟩⟩
  have hnot0 :
      0 ∉ {N : ℕ | (⊤ : SimpleGraph (Fin N)).IsEdgeRamsey
        (multicolorRepeatedTarget H (⊤ : SimpleGraph (ULift.{u} (Fin 1))) k)} := by
    rw [Set.mem_ofPred_eq, isEdgeRamsey_multicolorRepeatedTarget_iff]
    intro h
    let C₀ : (⊤ : SimpleGraph (Fin 0)).EdgeLabeling (Fin (k + 1)) := fun _ ↦ 0
    rcases h C₀ with ⟨_, ⟨f⟩⟩ | hlast
    · obtain ⟨w₀⟩ := ‹Nonempty W›
      exact (f w₀).elim0
    · obtain ⟨f⟩ := hlast
      exact (f (ULift.up 0)).elim0
  refine le_antisymm (Nat.sInf_le h1) (Nat.pos_of_ne_zero fun h0 ↦ ?_)
  exact hnot0 (h0 ▸ Nat.sInf_mem (s := {N : ℕ | _}) ⟨1, h1⟩)

/-- Two-color specialization at `k = 1`: `multicolorRepeatedRamsey H G₀ 1` coincides with the
two-color edge-Ramsey number `edgeRamseyNumber₂ H G₀`. -/
theorem multicolorRepeatedRamsey_one_eq_edgeRamseyNumber₂ {W U : Type u} (H : SimpleGraph W)
    (G₀ : SimpleGraph U) :
    multicolorRepeatedRamsey H G₀ 1 = edgeRamseyNumber₂ H G₀ := by
  rw [multicolorRepeatedRamsey_def, edgeRamseyNumber_def, edgeRamseyNumber₂_def]
  congr 1
  ext N
  simp only [Set.mem_ofPred_eq, isEdgeRamsey_multicolorRepeatedTarget_iff, isEdgeRamsey₂_iff]
  refine forall_congr' fun C ↦ ?_
  have hcast :
      (∃ i : Fin 1, H ⊑ C.labelGraph i.castSucc) ↔ H ⊑ C.labelGraph 0 :=
    ⟨fun ⟨i, hi⟩ ↦ by rwa [Subsingleton.elim i 0] at hi, fun h ↦ ⟨0, h⟩⟩
  rw [hcast]
  rfl

/-- Two-color specialization at `k = 1` for graph–clique Ramsey numbers:
`multicolorGraphCliqueRamsey H 1 m` coincides with `edgeRamseyNumber₂ H (⊤ : SimpleGraph (Fin m))`.
-/
theorem multicolorGraphCliqueRamsey_one_eq_edgeRamseyNumber₂ {W : Type u} (H : SimpleGraph W)
    (m : ℕ) :
    multicolorGraphCliqueRamsey H 1 m = edgeRamseyNumber₂ H (⊤ : SimpleGraph (Fin m)) := by
  rw [multicolorGraphCliqueRamsey_def, multicolorRepeatedRamsey_one_eq_edgeRamseyNumber₂,
    edgeRamseyNumber₂_def, edgeRamseyNumber₂_def]
  congr 1
  ext N
  exact isEdgeRamsey₂_iff_of_target_iso _root_.SimpleGraph.Iso.refl (topUliftIso.{u} m)

/-- Target monotonicity of `multicolorRepeatedRamsey` under `H₁ ⊑ H₂` and `G₁ ⊑ G₂`. -/
theorem multicolorRepeatedRamsey_mono {W₁ U₁ : Type u} {W₂ U₂ : Type v} [Finite W₂] [Finite U₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {G₁ : SimpleGraph U₁} {G₂ : SimpleGraph U₂}
    (k : ℕ) (hH : H₁ ⊑ H₂) (hG : G₁ ⊑ G₂) :
    multicolorRepeatedRamsey H₁ G₁ k ≤ multicolorRepeatedRamsey H₂ G₂ k := by
  have h2 : multicolorRepeatedRamsey H₂ G₂ k ≤ multicolorRepeatedRamsey H₂ G₂ k := le_rfl
  rw [multicolorRepeatedRamsey_le_iff] at h2
  rw [multicolorRepeatedRamsey_def, edgeRamseyNumber_def]
  refine Nat.sInf_le ?_
  rw [Set.mem_ofPred_eq, isEdgeRamsey_multicolorRepeatedTarget_iff]
  intro C
  rcases h2 C with ⟨i, hi⟩ | hlast
  · exact Or.inl ⟨i, hH.trans hi⟩
  · exact Or.inr (hG.trans hlast)

/-- Left target monotonicity of `multicolorGraphCliqueRamsey` under `H₁ ⊑ H₂`. -/
theorem multicolorGraphCliqueRamsey_mono_left {W₁ : Type u} {W₂ : Type v} [Finite W₂]
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (k m : ℕ) (hH : H₁ ⊑ H₂) :
    multicolorGraphCliqueRamsey H₁ k m ≤ multicolorGraphCliqueRamsey H₂ k m :=
  multicolorRepeatedRamsey_mono k hH
    ((topUliftIso.{u} m).isContained.trans (topUliftIso.{v} m).isContained')

/-- Clique-size monotonicity of `multicolorGraphCliqueRamsey` under `m₁ ≤ m₂`. -/
theorem multicolorGraphCliqueRamsey_mono_right {W : Type u} [Finite W] (H : SimpleGraph W)
    (k : ℕ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    multicolorGraphCliqueRamsey H k m₁ ≤ multicolorGraphCliqueRamsey H k m₂ := by
  refine multicolorRepeatedRamsey_mono k IsContained.rfl ?_
  have hfin : (⊤ : SimpleGraph (Fin m₁)) ⊑ (⊤ : SimpleGraph (Fin m₂)) :=
    isContained_top_iff.mpr ⟨Fin.castLEEmb hm⟩
  exact (topUliftIso.{u} m₁).isContained.trans (hfin.trans (topUliftIso.{u} m₂).isContained')

/-- Color monotonicity of `multicolorRepeatedRamsey`: if `H` has at least one edge and `k₁ ≤ k₂`,
then `multicolorRepeatedRamsey H G₀ k₁ ≤ multicolorRepeatedRamsey H G₀ k₂`. -/
theorem multicolorRepeatedRamsey_mono_colors {W U : Type u} [Finite W] [Finite U]
    {H : SimpleGraph W} (G₀ : SimpleGraph U) (hH : H.edgeSet.Nonempty) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) :
    multicolorRepeatedRamsey H G₀ k₁ ≤ multicolorRepeatedRamsey H G₀ k₂ := by
  have hHbot : H ≠ ⊥ := by
    rintro rfl
    simp at hH
  rw [multicolorRepeatedRamsey_le_iff]
  have h2 := (multicolorRepeatedRamsey_le_iff (H := H) (G₀ := G₀) (k := k₂)).mp le_rfl
  intro C
  let ι : Fin (k₁ + 1) → Fin (k₂ + 1) :=
    Fin.lastCases (Fin.last k₂) (fun i ↦ ⟨i.val, Nat.lt_succ_of_lt (lt_of_lt_of_le i.isLt hk)⟩)
  have hι_inj : Function.Injective ι := by
    intro a
    refine a.lastCases ?_ (fun i ↦ ?_)
    · intro b
      refine b.lastCases (fun _ ↦ rfl) (fun j hab ↦ ?_)
      have hval : (ι (Fin.last k₁)).val = (ι j.castSucc).val := congrArg Fin.val hab
      simp only [ι, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.val_last] at hval
      omega
    · intro b
      refine b.lastCases (fun hab ↦ ?_) (fun j hab ↦ ?_)
      · have hval : (ι i.castSucc).val = (ι (Fin.last k₁)).val := congrArg Fin.val hab
        simp only [ι, Fin.lastCases_last, Fin.lastCases_castSucc, Fin.val_last] at hval
        omega
      · have hval : (ι i.castSucc).val = (ι j.castSucc).val := congrArg Fin.val hab
        simp only [ι, Fin.lastCases_castSucc] at hval
        exact congrArg Fin.castSucc (Fin.ext hval)
  rcases h2 (C.compRight ι) with ⟨j, hj⟩ | hlast
  · by_cases hjk₁ : j.val < k₁
    · let i : Fin k₁ := ⟨j.val, hjk₁⟩
      have hιi : ι i.castSucc = j.castSucc := by
        simp only [ι, Fin.lastCases_castSucc]
        ext
        rfl
      rw [← hιi, C.labelGraph_compRight_of_injective hι_inj] at hj
      exact Or.inl ⟨i, hj⟩
    · have hbot_lg : (C.compRight ι).labelGraph j.castSucc = ⊥ := by
        ext x y
        rw [EdgeLabeling.labelGraph_adj]
        simp only [bot_adj, iff_false, not_exists, EdgeLabeling.compRight_apply]
        intro hadj hEq
        have hval := congrArg Fin.val hEq
        rcases (C ⟨s(x, y), hadj⟩).eq_castSucc_or_eq_last with ⟨i, hi⟩ | hi
        · rw [hi] at hval
          simp only [ι, Fin.lastCases_castSucc, Fin.val_castSucc] at hval
          omega
        · rw [hi] at hval
          simp only [ι, Fin.lastCases_last, Fin.val_last, Fin.val_castSucc] at hval
          have _hjlt := j.isLt
          omega
      exact False.elim (free_bot hHbot (hbot_lg ▸ hj))
  · have hι_last : ι (Fin.last k₁) = Fin.last k₂ := by
      simp [ι]
    rw [← hι_last, C.labelGraph_compRight_of_injective hι_inj] at hlast
    exact Or.inr hlast

/-- Color monotonicity of `multicolorGraphCliqueRamsey`: if `H` has at least one edge and
`k₁ ≤ k₂`, then `multicolorGraphCliqueRamsey H k₁ m ≤ multicolorGraphCliqueRamsey H k₂ m`. -/
theorem multicolorGraphCliqueRamsey_mono_colors {W : Type u} [Finite W] {H : SimpleGraph W}
    (hH : H.edgeSet.Nonempty) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (m : ℕ) :
    multicolorGraphCliqueRamsey H k₁ m ≤ multicolorGraphCliqueRamsey H k₂ m :=
  multicolorRepeatedRamsey_mono_colors (⊤ : SimpleGraph (ULift.{u} (Fin m))) hH hk

/-- Exact evaluation for a single-edge target `K_2`:
`multicolorGraphCliqueRamsey (⊤ : SimpleGraph (Fin 2)) k m = m` for all `k, m : ℕ`. -/
@[simp]
theorem multicolorGraphCliqueRamsey_top_fin_two (k m : ℕ) :
    multicolorGraphCliqueRamsey (⊤ : SimpleGraph (Fin 2)) k m = m := by
  apply le_antisymm
  · rw [multicolorGraphCliqueRamsey_le_iff]
    intro C
    by_cases hex : ∃ e : (⊤ : SimpleGraph (Fin m)).edgeSet, C e ≠ Fin.last k
    · obtain ⟨⟨s, hs⟩, hne⟩ := hex
      induction s using Sym2.inductionOn with
      | mk x y =>
        let i : Fin k := (C ⟨s(x, y), hs⟩).castPred hne
        have hi : i.castSucc = C ⟨s(x, y), hs⟩ := Fin.castSucc_castPred _ hne
        refine Or.inl ⟨i, ?_⟩
        have hadj : (C.labelGraph i.castSucc).Adj x y :=
          (EdgeLabeling.labelGraph_adj x y).mpr ⟨hs, hi.symm⟩
        refine ⟨⟨⟨fun a ↦ if a = 0 then x else y, fun {a b} hab ↦ ?_⟩, fun a b hab ↦ ?_⟩⟩
        · fin_cases a <;> fin_cases b
          exacts [(hab rfl).elim, hadj, hadj.symm, (hab rfl).elim]
        · fin_cases a <;> fin_cases b
          exacts [rfl, (hs hab).elim, (hs hab.symm).elim, rfl]
    · push Not at hex
      refine Or.inr ?_
      have hlg : C.labelGraph (Fin.last k) = ⊤ := by
        ext x y
        rw [EdgeLabeling.labelGraph_adj]
        exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, hex ⟨s(x, y), h⟩⟩⟩
      rw [hlg]
      exact IsContained.rfl
  · by_contra! hlt
    have hlt_self : multicolorGraphCliqueRamsey (⊤ : SimpleGraph (Fin 2)) k m <
        multicolorGraphCliqueRamsey (⊤ : SimpleGraph (Fin 2)) k m := by
      rw [lt_multicolorGraphCliqueRamsey_iff]
      set N := multicolorGraphCliqueRamsey (⊤ : SimpleGraph (Fin 2)) k m
      let C₀ : (⊤ : SimpleGraph (Fin N)).EdgeLabeling (Fin (k + 1)) := fun _ ↦ Fin.last k
      refine ⟨C₀, fun i ⟨f⟩ ↦ ?_, fun ⟨f⟩ ↦ ?_⟩
      · have hadj : (C₀.labelGraph i.castSucc).Adj (f 0) (f 1) :=
          f.toHom.map_adj (by decide : (⊤ : SimpleGraph (Fin 2)).Adj 0 1)
        rw [EdgeLabeling.labelGraph_adj] at hadj
        obtain ⟨_, hEq⟩ := hadj
        exact Fin.castSucc_ne_last i hEq.symm
      · have hcard : m ≤ N := by
          simpa using Fintype.card_le_of_injective f f.injective
        omega
    exact lt_irrefl _ hlt_self

end MulticolorRamsey

/-! ### 2. Uniform Graph Blowups, Structural Functoriality, and Odd-Girth Invariance -/

section UniformBlowup

/-- The uniform `r`-blowup `F[r]` of a simple graph `F` on `V`, defined on `V × Fin r` as the
pullback `F.comap Prod.fst` along the first projection. -/
@[expose]
def uniformBlowup {V : Type*} (F : SimpleGraph V) (r : ℕ) : SimpleGraph (V × Fin r) :=
  F.comap Prod.fst

/-- Definitional unfolding of `PaperLib.SimpleGraph.uniformBlowup`. -/
lemma uniformBlowup_def {V : Type*} (F : SimpleGraph V) (r : ℕ) :
    uniformBlowup F r = F.comap Prod.fst :=
  rfl

@[simp, grind =]
lemma uniformBlowup_adj {V : Type*} {F : SimpleGraph V} {r : ℕ} {x y : V × Fin r} :
    (uniformBlowup F r).Adj x y ↔ F.Adj x.1 y.1 :=
  Iff.rfl

/-- Adjacency in `uniformBlowup F r` is decidable whenever adjacency in `F` is decidable. -/
instance instDecidableRelUniformBlowupAdj {V : Type*} (F : SimpleGraph V) [DecidableRel F.Adj]
    (r : ℕ) : DecidableRel (uniformBlowup F r).Adj :=
  fun x y ↦ inferInstanceAs (Decidable (F.Adj x.1 y.1))

/-- `uniformBlowup F r` is a graph blow-up of `F` along `Prod.fst`. -/
theorem isBlowupOf_uniformBlowup {V : Type*} (F : SimpleGraph V) (r : ℕ) :
    IsBlowupOf (uniformBlowup F r) F Prod.fst :=
  isBlowupOf_comap F Prod.fst

/-- `uniformBlowup F r` is a graph blow-up of `F`. -/
theorem isBlowup_uniformBlowup {V : Type*} (F : SimpleGraph V) (r : ℕ) :
    IsBlowup (uniformBlowup F r) F :=
  isBlowup_iff.mpr ⟨Prod.fst, isBlowupOf_uniformBlowup F r⟩

/-- Every fiber `Prod.fst ⁻¹' {v}` is an independent set in `uniformBlowup F r`. -/
theorem isIndepSet_fiber_uniformBlowup {V : Type*} (F : SimpleGraph V) (r : ℕ) (v : V) :
    (uniformBlowup F r).IsIndepSet (Prod.fst ⁻¹' {v}) :=
  (isBlowupOf_uniformBlowup F r).isIndepSet_fiber v

/-- Every product fiber `{v} ×ˢ Set.univ` is an independent set in `uniformBlowup F r`. -/
theorem isIndepSet_singleton_prod_uniformBlowup {V : Type*} (F : SimpleGraph V) (r : ℕ) (v : V) :
    (uniformBlowup F r).IsIndepSet ({v} ×ˢ (Set.univ : Set (Fin r))) := by
  intro x hx y hy _ hadj
  rw [uniformBlowup_adj, Set.mem_singleton_iff.mp hx.1, Set.mem_singleton_iff.mp hy.1] at hadj
  exact F.loopless.irrefl v hadj

/-- At `r = 0`, `uniformBlowup F 0` is the empty graph `⊥` on `V × Fin 0`. -/
@[simp]
theorem uniformBlowup_zero_eq_bot {V : Type*} (F : SimpleGraph V) :
    uniformBlowup F 0 = ⊥ := by
  ext x
  exact x.2.elim0

/-- Canonical graph isomorphism `uniformBlowup F 1 ≃g F` projecting `(v, 0) ↦ v`. -/
def uniformBlowupOneIso {V : Type*} (F : SimpleGraph V) : uniformBlowup F 1 ≃g F where
  toFun x := x.1
  invFun v := (v, 0)
  left_inv x := Prod.ext rfl (Subsingleton.elim 0 x.2)
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp]
lemma uniformBlowupOneIso_apply {V : Type*} (F : SimpleGraph V) (x : V × Fin 1) :
    uniformBlowupOneIso F x = x.1 := by
  rfl

@[simp]
lemma uniformBlowupOneIso_symm_apply {V : Type*} (F : SimpleGraph V) (v : V) :
    (uniformBlowupOneIso F).symm v = (v, 0) := by
  rfl

/-- Canonical associativity isomorphism
`uniformBlowup (uniformBlowup F r) s ≃g uniformBlowup F (r * s)` via `finProdFinEquiv`. -/
def uniformBlowupAssocIso {V : Type*} (F : SimpleGraph V) (r s : ℕ) :
    uniformBlowup (uniformBlowup F r) s ≃g uniformBlowup F (r * s) where
  toEquiv := (Equiv.prodAssoc V (Fin r) (Fin s)).trans
    (Equiv.prodCongr (Equiv.refl V) finProdFinEquiv)
  map_rel_iff' := Iff.rfl

@[simp]
lemma uniformBlowupAssocIso_apply {V : Type*} (F : SimpleGraph V) (r s : ℕ)
    (x : (V × Fin r) × Fin s) :
    uniformBlowupAssocIso F r s x = (x.1.1, finProdFinEquiv (x.1.2, x.2)) := by
  rfl

@[simp]
lemma uniformBlowupAssocIso_symm_apply {V : Type*} (F : SimpleGraph V) (r s : ℕ)
    (y : V × Fin (r * s)) :
    (uniformBlowupAssocIso F r s).symm y =
      ((y.1, (finProdFinEquiv.symm y.2).1), (finProdFinEquiv.symm y.2).2) := by
  rfl

/-- Functoriality of `uniformBlowup` on graph isomorphisms: `F₁ ≃g F₂` induces
`uniformBlowup F₁ r ≃g uniformBlowup F₂ r`. -/
def Iso.uniformBlowupIso {V₁ V₂ : Type*} {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂}
    (e : F₁ ≃g F₂) (r : ℕ) : uniformBlowup F₁ r ≃g uniformBlowup F₂ r where
  toEquiv := Equiv.prodCongr e.toEquiv (Equiv.refl (Fin r))
  map_rel_iff' := e.map_rel_iff

@[simp]
lemma Iso.uniformBlowupIso_apply {V₁ V₂ : Type*} {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂}
    (e : F₁ ≃g F₂) (r : ℕ) (x : V₁ × Fin r) :
    Iso.uniformBlowupIso e r x = (e x.1, x.2) := by
  rfl

@[simp]
lemma Iso.uniformBlowupIso_symm_apply {V₁ V₂ : Type*} {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂}
    (e : F₁ ≃g F₂) (r : ℕ) (y : V₂ × Fin r) :
    (Iso.uniformBlowupIso e r).symm y = (e.symm y.1, y.2) := by
  rfl

@[simp]
lemma Iso.uniformBlowupIso_refl {V : Type*} (F : SimpleGraph V) (r : ℕ) :
    Iso.uniformBlowupIso (_root_.SimpleGraph.Iso.refl : F ≃g F) r =
      _root_.SimpleGraph.Iso.refl := by
  ext x <;> rfl

@[simp]
lemma Iso.uniformBlowupIso_comp {V₁ V₂ V₃ : Type*} {F₁ : SimpleGraph V₁} {F₂ : SimpleGraph V₂}
    {F₃ : SimpleGraph V₃} (e₂ : F₂ ≃g F₃) (e₁ : F₁ ≃g F₂) (r : ℕ) :
    Iso.uniformBlowupIso (e₂.comp e₁) r =
      (Iso.uniformBlowupIso e₂ r).comp (Iso.uniformBlowupIso e₁ r) := by
  ext x <;> rfl

/-- Canonical induced graph embedding `F ↪g uniformBlowup F r` sending `v ↦ (v, ⟨0, hr⟩)`
whenever `1 ≤ r`. -/
def uniformBlowupEmbedding {V : Type*} (F : SimpleGraph V) {r : ℕ} (hr : 1 ≤ r) :
    F ↪g uniformBlowup F r where
  toFun v := (v, ⟨0, hr⟩)
  inj' _ _ h := congrArg Prod.fst h
  map_rel_iff' := Iff.rfl

@[simp]
lemma uniformBlowupEmbedding_apply {V : Type*} (F : SimpleGraph V) {r : ℕ} (hr : 1 ≤ r) (v : V) :
    uniformBlowupEmbedding F hr v = (v, ⟨0, hr⟩) := by
  rfl

/-- Whenever `1 ≤ r`, `F` embeds as a copy inside `uniformBlowup F r`. -/
theorem isContained_uniformBlowup {V : Type*} (F : SimpleGraph V) {r : ℕ} (hr : 1 ≤ r) :
    F ⊑ uniformBlowup F r :=
  (uniformBlowupEmbedding F hr).isContained

/-- Pulling an `n`-coloring of `F` back along `Prod.fst` yields an `n`-coloring of
`uniformBlowup F r`. -/
theorem Colorable.uniformBlowup {V : Type*} {F : SimpleGraph V} {n : ℕ} (h : F.Colorable n)
    (r : ℕ) : (uniformBlowup F r).Colorable n := by
  obtain ⟨C⟩ := h
  exact ⟨C.comp (isBlowupOf_uniformBlowup F r).toHom⟩

/-- Whenever `1 ≤ r`, `uniformBlowup F r` is `n`-colorable if and only if `F` is `n`-colorable. -/
@[simp, grind =]
theorem colorable_uniformBlowup_iff {V : Type*} {F : SimpleGraph V} {r : ℕ} (hr : 1 ≤ r)
    {n : ℕ} :
    (uniformBlowup F r).Colorable n ↔ F.Colorable n :=
  ⟨fun ⟨C⟩ ↦ ⟨C.comp (uniformBlowupEmbedding F hr).toHom⟩,
    fun h ↦ Colorable.uniformBlowup h r⟩

/-- Whenever `1 ≤ r`, `uniformBlowup F r` has the same chromatic number as `F`. -/
@[simp]
theorem chromaticNumber_uniformBlowup {V : Type*} (F : SimpleGraph V) {r : ℕ} (hr : 1 ≤ r) :
    (uniformBlowup F r).chromaticNumber = F.chromaticNumber := by
  apply le_antisymm
  · cases hχ : F.chromaticNumber with
    | top => exact le_top
    | coe n =>
      rw [chromaticNumber_le_iff_colorable, colorable_uniformBlowup_iff hr,
        ← chromaticNumber_le_iff_colorable, hχ]
  · cases hχ : (uniformBlowup F r).chromaticNumber with
    | top => exact le_top
    | coe n =>
      rw [chromaticNumber_le_iff_colorable, ← colorable_uniformBlowup_iff hr,
        ← chromaticNumber_le_iff_colorable, hχ]

/-- Every graph blow-up `G` of `F` along `f : U → V` has extended odd girth at least that of `F`.
-/
theorem IsBlowupOf.le_eoddGirth {U V : Type*} {G : SimpleGraph U} {F : SimpleGraph V}
    {f : U → V} (h : IsBlowupOf G F f) : F.eoddGirth ≤ G.eoddGirth := by
  rw [_root_.SimpleGraph.le_eoddGirth]
  intro u w _ hodd
  have hodd_map : Odd (w.map h.toHom).length := by
    rw [w.length_map]
    exact hodd
  exact ((w.map h.toHom).eoddGirth_le_length_of_odd hodd_map).trans_eq
    (congrArg Nat.cast (w.length_map h.toHom))

/-- Every graph blow-up `G` of `F` satisfies `F.eoddGirth ≤ G.eoddGirth`. -/
theorem IsBlowup.le_eoddGirth {U V : Type*} {G : SimpleGraph U} {F : SimpleGraph V}
    (h : IsBlowup G F) : F.eoddGirth ≤ G.eoddGirth := by
  obtain ⟨_, hf⟩ := isBlowup_iff.mp h
  exact IsBlowupOf.le_eoddGirth hf

/-- For every `r : ℕ`, `F.eoddGirth ≤ (uniformBlowup F r).eoddGirth`. -/
theorem le_eoddGirth_uniformBlowup {V : Type*} (F : SimpleGraph V) (r : ℕ) :
    F.eoddGirth ≤ (uniformBlowup F r).eoddGirth :=
  IsBlowupOf.le_eoddGirth (isBlowupOf_uniformBlowup F r)

/-- Whenever `1 ≤ r`, the extended odd girth of `uniformBlowup F r` equals `F.eoddGirth`. -/
@[simp]
theorem eoddGirth_uniformBlowup_of_one_le {V : Type*} (F : SimpleGraph V) {r : ℕ} (hr : 1 ≤ r) :
    (uniformBlowup F r).eoddGirth = F.eoddGirth :=
  le_antisymm (isContained_uniformBlowup F hr).eoddGirth_le (le_eoddGirth_uniformBlowup F r)

private lemma eoddGirth_cycleGraph_odd_le {j : ℕ} (hj : 1 ≤ j) :
    (cycleGraph (2 * j + 1)).eoddGirth ≤ (2 * j + 1 : ℕ∞) := by
  obtain ⟨m, hm⟩ : ∃ m, 2 * j + 1 = m + 3 := ⟨2 * j - 2, by omega⟩
  have hc : (cycleGraph.cycle m).IsCycle := cycleGraph.isCycle_cycle
  have hlen : (cycleGraph.cycle m).length = m + 3 := cycleGraph.length_cycle
  have hodd : Odd (cycleGraph.cycle m).length := ⟨j, by omega⟩
  have hle : (cycleGraph (m + 3)).eoddGirth ≤ ((m + 3 : ℕ) : ℕ∞) :=
    (hc.eoddGirth_le_length hodd).trans_eq (congrArg Nat.cast hlen)
  rw [hm]
  exact hle.trans_eq (by norm_cast; omega)

/-- If `(2 * ℓ + 3 : ℕ∞) ≤ F.eoddGirth`, then for every `r : ℕ` and every `1 ≤ j ≤ ℓ`, the
uniform blowup `uniformBlowup F r` contains no copy of the odd cycle `cycleGraph (2 * j + 1)`. -/
theorem not_cycleGraph_isContained_uniformBlowup_of_eoddGirth_ge {V : Type*} {F : SimpleGraph V}
    {j ℓ : ℕ} (hj : 1 ≤ j) (hjℓ : j ≤ ℓ) (hg : (2 * ℓ + 3 : ℕ∞) ≤ F.eoddGirth) (r : ℕ) :
    ¬ (cycleGraph (2 * j + 1) ⊑ uniformBlowup F r) := by
  intro hc
  have hle : (2 * ℓ + 3 : ℕ∞) ≤ (2 * j + 1 : ℕ∞) :=
    hg.trans ((le_eoddGirth_uniformBlowup F r).trans
      (hc.eoddGirth_le.trans (eoddGirth_cycleGraph_odd_le hj)))
  have hnat : 2 * ℓ + 3 ≤ 2 * j + 1 := by exact_mod_cast hle
  omega

/-- Specialization at `j = ℓ`: if `1 ≤ ℓ` and `(2 * ℓ + 3 : ℕ∞) ≤ F.eoddGirth`, then
`uniformBlowup F r` contains no copy of `cycleGraph (2 * ℓ + 1)` for any `r : ℕ`. -/
theorem not_cycleGraph_two_mul_add_one_isContained_uniformBlowup {V : Type*} {F : SimpleGraph V}
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hg : (2 * ℓ + 3 : ℕ∞) ≤ F.eoddGirth) (r : ℕ) :
    ¬ (cycleGraph (2 * ℓ + 1) ⊑ uniformBlowup F r) :=
  not_cycleGraph_isContained_uniformBlowup_of_eoddGirth_ge hℓ le_rfl hg r

/-- Sharpness witness (base graph): `K_3` on `Fin 3` contains no copy of `cycleGraph 5`. -/
theorem not_cycleGraph_five_isContained_top_fin_three :
    ¬ (cycleGraph 5 ⊑ (⊤ : SimpleGraph (Fin 3))) := by
  rintro ⟨f⟩
  have hcard : 5 ≤ 3 := by simpa using Fintype.card_le_of_injective f f.injective
  omega

/-- Sharpness witness (2-blowup): although `K_3` is `C_5`-free, its uniform `2`-blowup
`uniformBlowup (⊤ : SimpleGraph (Fin 3)) 2` contains an explicit copy of `cycleGraph 5`, showing
that `C_5`-freeness (without `5 ≤ eoddGirth`) is not preserved by uniform blowups. -/
theorem cycleGraph_five_isContained_uniformBlowup_top_fin_three_two :
    cycleGraph 5 ⊑ uniformBlowup (⊤ : SimpleGraph (Fin 3)) 2 := by
  let φ : Fin 5 → Fin 3 × Fin 2 := ![(0, 0), (1, 0), (2, 0), (0, 1), (1, 1)]
  refine ⟨⟨⟨φ, fun {x y} ↦ ?_⟩, fun x y ↦ ?_⟩⟩
  · fin_cases x <;> fin_cases y <;> decide
  · fin_cases x <;> fin_cases y <;> decide

end UniformBlowup

/-! ### 3. Blowup Independent-Set Fiber Counting and Binomial Bounds -/

section IndepSetAndBinomialBounds

/-- If `F` on a finite vertex type `V` satisfies `t ≤ Fintype.card V` and `F.IndepSetFree t`, then
the number of `m`-element independent sets in `uniformBlowup F r` is at most
`(Fintype.card V).choose t * (t * r).choose m`. -/
theorem ncard_isIndepSet_uniformBlowup_le {V : Type*} [Fintype V] (F : SimpleGraph V)
    {t : ℕ} (ht : t ≤ Fintype.card V) (hF : F.IndepSetFree t) (r m : ℕ) :
    {M : Finset (V × Fin r) |
      M.card = m ∧ (uniformBlowup F r).IsIndepSet (M : Set (V × Fin r))}.ncard ≤
        (Fintype.card V).choose t * (t * r).choose m := by
  classical
  let 𝒜 : Finset (Finset (V × Fin r)) :=
    (Finset.powersetCard m Finset.univ).filter fun M ↦
      (uniformBlowup F r).IsIndepSet (M : Set (V × Fin r))
  have hcoe :
      (𝒜 : Set (Finset (V × Fin r))) =
        {M : Finset (V × Fin r) |
          M.card = m ∧ (uniformBlowup F r).IsIndepSet (M : Set (V × Fin r))} := by
    ext M
    simp [𝒜, Finset.mem_powersetCard]
  rw [← hcoe, Set.ncard_coe_finset]
  let ℬ : Finset (Finset (V × Fin r)) :=
    (Finset.powersetCard t (Finset.univ : Finset V)).biUnion fun T ↦
      Finset.powersetCard m (T ×ˢ (Finset.univ : Finset (Fin r)))
  have hsub : 𝒜 ⊆ ℬ := by
    intro M hM
    simp only [𝒜, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hM
    obtain ⟨hm_card, hM_ind⟩ := hM
    let S : Finset V := M.image Prod.fst
    have hS_ind : F.IsIndepSet (S : Set V) := by
      rw [Finset.coe_image]
      exact (isBlowupOf_uniformBlowup F r).isIndepSet_image hM_ind
    have hS_lt : S.card < t := by
      by_contra! hge
      obtain ⟨S', hS'sub, hS'card⟩ := Finset.exists_subset_card_eq hge
      exact hF S' ⟨hS_ind.mono (Finset.coe_subset.mpr hS'sub), hS'card⟩
    have hdiff : t - S.card ≤ ((Finset.univ : Finset V) \ S).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
      omega
    obtain ⟨D, hDsub, hDcard⟩ := Finset.exists_subset_card_eq hdiff
    let T : Finset V := S ∪ D
    have hdisj : Disjoint S D := Finset.disjoint_sdiff.mono_right hDsub
    have hTcard : T.card = t := by
      rw [Finset.card_union_of_disjoint hdisj, hDcard, Nat.add_sub_of_le hS_lt.le]
    refine Finset.mem_biUnion.mpr
      ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩, ?_⟩
    refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, hm_card⟩
    exact Finset.mem_product.mpr
      ⟨Finset.subset_union_left (Finset.mem_image_of_mem Prod.fst hx), Finset.mem_univ x.2⟩
  calc 𝒜.card
      ≤ ℬ.card := Finset.card_le_card hsub
    _ ≤ ∑ T ∈ Finset.powersetCard t (Finset.univ : Finset V),
          (Finset.powersetCard m (T ×ˢ (Finset.univ : Finset (Fin r)))).card :=
        Finset.card_biUnion_le
    _ = ∑ _ ∈ Finset.powersetCard t (Finset.univ : Finset V), (t * r).choose m := by
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        have hTcard : T.card = t := (Finset.mem_powersetCard.mp hT).2
        rw [Finset.card_powersetCard, Finset.card_product, hTcard, Finset.card_univ,
          Fintype.card_fin]
    _ = (Fintype.card V).choose t * (t * r).choose m := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]

/-- `Finset.filter` formulation of `ncard_isIndepSet_uniformBlowup_le`: under `t ≤ Fintype.card V`
and `F.IndepSetFree t`, the filtered `m`-subset family of `V × Fin r` consisting of independent
sets in `uniformBlowup F r` has cardinality at most `(Fintype.card V).choose t * (t * r).choose m`.
-/
theorem card_filter_isIndepSet_uniformBlowup_le {V : Type*} [Fintype V] [DecidableEq V]
    (F : SimpleGraph V) [DecidableRel F.Adj] {t : ℕ} (ht : t ≤ Fintype.card V)
    (hF : F.IndepSetFree t) (r m : ℕ) :
    ((Finset.powersetCard m (Finset.univ : Finset (V × Fin r))).filter
      (fun M ↦ (uniformBlowup F r).IsNIndepSet m M)).card ≤
        (Fintype.card V).choose t * (t * r).choose m := by
  have hcoe :
      ((((Finset.powersetCard m (Finset.univ : Finset (V × Fin r))).filter
        (fun M ↦ (uniformBlowup F r).IsNIndepSet m M)) :
          Finset (Finset (V × Fin r))) : Set (Finset (V × Fin r))) =
        {M : Finset (V × Fin r) |
          M.card = m ∧ (uniformBlowup F r).IsIndepSet (M : Set (V × Fin r))} := by
    ext M
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, isNIndepSet_iff, Set.mem_ofPred_eq]
    tauto
  rw [← Set.ncard_coe_finset, hcoe]
  exact ncard_isIndepSet_uniformBlowup_le F ht hF r m

private lemma pow_mul_descFactorial_le {t n : ℕ} (htn : t ≤ n) (r : ℕ) :
    ∀ {m : ℕ}, m ≤ t * r → n ^ m * (t * r).descFactorial m ≤ t ^ m * (n * r).descFactorial m
  | 0, _ => by simp
  | m + 1, hm => by
    have hm' : m ≤ t * r := Nat.le_of_succ_le hm
    have htr_nr : t * r ≤ n * r := Nat.mul_le_mul_right r htn
    have ih := pow_mul_descFactorial_le htn r hm'
    have hstep : n * (t * r - m) ≤ t * (n * r - m) := by
      have h1 : n * (t * r - m) + n * m = n * (t * r) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hm']
      have h2 : t * (n * r - m) + t * m = t * (n * r) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel (hm'.trans htr_nr)]
      have h3 : t * m ≤ n * m := Nat.mul_le_mul_right m htn
      nlinarith
    calc n ^ (m + 1) * (t * r).descFactorial (m + 1)
        = (n * (t * r - m)) * (n ^ m * (t * r).descFactorial m) := by
            rw [pow_succ, Nat.descFactorial_succ]
            ring
      _ ≤ (t * (n * r - m)) * (t ^ m * (n * r).descFactorial m) := Nat.mul_le_mul hstep ih
      _ = t ^ (m + 1) * (n * r).descFactorial (m + 1) := by
            rw [pow_succ, Nat.descFactorial_succ]
            ring

/-- Exact polynomial binomial ratio inequality in `ℕ`: for `t ≤ n`,
`n ^ m * (t * r).choose m ≤ t ^ m * (n * r).choose m`. -/
theorem pow_mul_choose_le_pow_mul_choose {t n : ℕ} (htn : t ≤ n) (r m : ℕ) :
    n ^ m * (t * r).choose m ≤ t ^ m * (n * r).choose m := by
  by_cases hm : m ≤ t * r
  · have hprod := pow_mul_descFactorial_le htn r hm
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose] at hprod
    have hprod' : m.factorial * (n ^ m * (t * r).choose m) ≤
        m.factorial * (t ^ m * (n * r).choose m) := by
      linarith
    exact Nat.le_of_mul_le_mul_left hprod' m.factorial_pos
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp hm), Nat.mul_zero]
    exact Nat.zero_le _

/-- Real binomial ratio bound: for `t ≤ n` and `1 ≤ n`,
`((t * r).choose m : ℝ) ≤ ((t : ℝ) / (n : ℝ)) ^ m * ((n * r).choose m : ℝ)`. -/
theorem cast_choose_mul_le_div_pow_mul_choose {t n : ℕ} (htn : t ≤ n) (hn : 1 ≤ n) (r m : ℕ) :
    ((t * r).choose m : ℝ) ≤ ((t : ℝ) / (n : ℝ)) ^ m * ((n * r).choose m : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ m := by positivity
  rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ hn_pos]
  have hnat : ((n ^ m * (t * r).choose m : ℕ) : ℝ) ≤ ((t ^ m * (n * r).choose m : ℕ) : ℝ) := by
    exact_mod_cast pow_mul_choose_le_pow_mul_choose htn r m
  push_cast at hnat
  linarith

/-- Elementary exponential upper bound on binomial coefficients: for `1 ≤ m` and any `N : ℕ`,
`(N.choose m : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (m : ℝ)) ^ m`. -/
theorem cast_choose_le_exp_mul_div_pow (N : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (N.choose m : ℝ) ≤ (Real.exp 1 * (N : ℝ) / (m : ℝ)) ^ m := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have h1 : (N.choose m : ℝ) ≤ (N : ℝ) ^ m / (m.factorial : ℝ) := Nat.choose_le_pow_div m N
  have h2 : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ Real.exp (m : ℝ) :=
    Real.pow_div_factorial_le_exp (x := (m : ℝ)) hm_pos.le m
  have h3 : (1 : ℝ) / (m.factorial : ℝ) ≤ (Real.exp 1 / (m : ℝ)) ^ m := by
    rw [div_pow, ← Real.exp_natCast_mul, mul_one,
      div_le_div_iff₀ (by positivity) (by positivity)]
    rw [div_le_iff₀ (by positivity)] at h2
    linarith
  calc (N.choose m : ℝ)
      ≤ (N : ℝ) ^ m / (m.factorial : ℝ) := h1
    _ = (N : ℝ) ^ m * (1 / (m.factorial : ℝ)) := by ring
    _ ≤ (N : ℝ) ^ m * (Real.exp 1 / (m : ℝ)) ^ m :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (Real.exp 1 * (N : ℝ) / (m : ℝ)) ^ m := by
        rw [← mul_pow]
        congr 1
        ring

end IndepSetAndBinomialBounds

end PaperLib.SimpleGraph

end
