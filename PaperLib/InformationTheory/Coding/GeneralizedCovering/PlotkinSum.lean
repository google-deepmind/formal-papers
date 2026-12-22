module

public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import PaperLib.InformationTheory.Coding.SpherePacking
public import TauCeti.InformationTheory.Coding.Reindex

import PaperLib.InformationTheory.Coding.ReedMuller.MinimumWeight
import TauCeti.Data.Matrix.DotProduct
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# The Plotkin $(u \mid u+v)$ Sum Construction

This module develops the $(u \mid u + v)$ Plotkin sum construction on `Submodule R (ι → A)` and
`TauCeti.LinearCode F ι`, together with lexicographic binary coordinate indexing and the recursive
Plotkin structure of binary Reed–Muller codes, proved unconditionally under standard Lean axioms:

1. **Ambient Plotkin map, equivalence, and Plotkin sum (`PaperLib.Submodule.plotkinSum`)**:
   `PaperLib.LinearMap.plotkinArrowMap` maps `(ι → A) × (ι → A)` linearly to `ι ⊕ ι → A` via
   `(u, v) ↦ Sum.elim u (u + v)` over any semiring `R` and `R`-semimodule `A`; over rings and
   additive commutative groups, `PaperLib.LinearEquiv.plotkinArrowEquiv` promotes it to a linear
   equivalence with inverse `w ↦ (w ∘ Sum.inl, w ∘ Sum.inr - w ∘ Sum.inl)`.
   `PaperLib.Submodule.plotkinSum C₁ C₂` is the image of `C₁.prod C₂` under
   `PaperLib.LinearMap.plotkinArrowMap`, equipped with membership, lattice, and functoriality APIs.
2. **Linear isomorphism, dimension, and cardinality**:
   `PaperLib.Submodule.plotkinSumEquivProd` identifies `plotkinSum C₁ C₂` linearly with `C₁ × C₂`,
   yielding additivity of `Module.finrank` and multiplicativity of `Nat.card`.
3. **Exact minimum distance**: `PaperLib.CodingTheory.hammingMinDist_plotkinSum` proves
   `d_H(C₁ ⊞_P C₂) = min (2 * d_H(C₁)) (d_H(C₂))` for nonzero codes, accompanied by the boundary
   formulas `PaperLib.CodingTheory.hammingMinDist_bot_plotkinSum` and
   `PaperLib.CodingTheory.hammingMinDist_plotkinSum_bot`.
4. **Euclidean dual**: `PaperLib.Submodule.mem_euclideanDual_plotkinSum_iff` characterizes
   `(plotkinSum C₁ C₂).euclideanDual` by `a + b ∈ C₁.euclideanDual` and `b ∈ C₂.euclideanDual`,
   yielding `PaperLib.Submodule.euclideanDualPlotkinSumEquiv` over any commutative ring and
   `PaperLib.CodingTheory.reindex_euclideanDual_plotkinSum_sumComm` in characteristic `2`.
5. **Covering radius subadditivity and concrete witness**:
   `PaperLib.CodingTheory.coveringRadius_plotkinSum_le` proves
   `coveringRadius (plotkinSum C₁ C₂) ≤ coveringRadius C₁ + coveringRadius C₂`, witnessed with
   equality on `Fin 2 → ZMod 2`.
6. **Binary indexing and binary Reed–Muller decomposition**:
   `PaperLib.ReedMuller.finTwoPowEquivFun` identifies `Fin (2 ^ m)` lexicographically with
   `Fin m → ZMod 2` compatibly with `splitFinTwoPowEquiv` and `funSplitEquiv`, and
   `PaperLib.ReedMuller.reedMullerCode_binary_eq_plotkinSum` establishes
   $\mathcal{R}_2(r, m + 1) \cong \mathcal{R}_2(r, m) \boxplus_{\mathrm{P}}
   \mathcal{R}_2(r - 1, m)$ along with exact binary dimension, minimum distance, Euclidean dual,
   and $\mathcal{R}_2(1, 2)$ witnesses.

## Main definitions

* `PaperLib.LinearMap.plotkinArrowMap`, `PaperLib.LinearEquiv.plotkinArrowEquiv`,
  `PaperLib.Submodule.plotkinSum`, `PaperLib.Submodule.plotkinSumEquivProd`,
  `PaperLib.Submodule.euclideanDualPlotkinSumEquiv`.
* `PaperLib.ReedMuller.splitFinTwoPowEquiv`, `PaperLib.ReedMuller.funSplitEquiv`,
  `PaperLib.ReedMuller.finTwoPowEquivFun`.

## Main results

* `PaperLib.LinearMap.plotkinArrowMap_apply`, `PaperLib.LinearEquiv.plotkinArrowEquiv_toLinearMap`,
  `PaperLib.Submodule.plotkinSum_def`, `PaperLib.Submodule.mem_plotkinSum_iff`,
  `PaperLib.Submodule.mem_plotkinSum_iff_exists`,
  `PaperLib.Submodule.sumElim_mem_plotkinSum_iff`, `PaperLib.Submodule.sumElim_mem_plotkinSum`,
  `PaperLib.Submodule.sumElim_self_mem_plotkinSum`,
  `PaperLib.Submodule.sumElim_zero_left_mem_plotkinSum`, `PaperLib.Submodule.plotkinSum_mono`,
  `PaperLib.Submodule.plotkinSum_le_plotkinSum_iff`, `PaperLib.Submodule.plotkinSum_inj`,
  `PaperLib.Submodule.bot_plotkinSum_bot`, `PaperLib.Submodule.top_plotkinSum_top`,
  `PaperLib.Submodule.plotkinSum_eq_bot_iff`, `PaperLib.Submodule.map_plotkinSum_sumCongr`,
  `PaperLib.Submodule.span_image_comp_plotkinSum`,
  `PaperLib.Submodule.plotkinSumEquivProd_apply_fst`,
  `PaperLib.Submodule.plotkinSumEquivProd_apply_snd`,
  `PaperLib.Submodule.plotkinSumEquivProd_symm_apply`,
  `PaperLib.Submodule.plotkinSumEquivProd_symm_apply_inl`,
  `PaperLib.Submodule.plotkinSumEquivProd_symm_apply_inr`,
  `PaperLib.Submodule.finrank_plotkinSum`, `PaperLib.Submodule.natCard_plotkinSum`.
* `PaperLib.CodingTheory.hammingMinDist_plotkinSum`,
  `PaperLib.CodingTheory.hammingMinDist_bot_plotkinSum`,
  `PaperLib.CodingTheory.hammingMinDist_plotkinSum_bot`.
* `PaperLib.Submodule.mem_euclideanDual_plotkinSum_iff`,
  `PaperLib.Submodule.map_signedEquiv_euclideanDual_plotkinSum`,
  `PaperLib.CodingTheory.isMonomialEquivalent_euclideanDual_plotkinSum`,
  `PaperLib.CodingTheory.reindex_euclideanDual_plotkinSum_sumComm`,
  `PaperLib.CodingTheory.euclideanDual_plotkinSum_eq_reindex_sumComm`,
  `PaperLib.CodingTheory.isPermutationEquivalent_euclideanDual_plotkinSum`.
* `PaperLib.CodingTheory.exists_mem_hammingDistInf_plotkinSum_le`,
  `PaperLib.CodingTheory.coveringRadius_plotkinSum_le`,
  `PaperLib.CodingTheory.top_plotkinSum_repetitionCode_fin_two_zmod_two`,
  `PaperLib.CodingTheory.finrank_top_plotkinSum_repetitionCode_fin_two_zmod_two`,
  `PaperLib.CodingTheory.hammingMinDist_top_plotkinSum_repetitionCode_fin_two_zmod_two`,
  `PaperLib.CodingTheory.coveringRadius_top_plotkinSum_repetitionCode_fin_two_zmod_two`,
  `PaperLib.CodingTheory.coveringRadius_top_plotkinSum_repetitionCode_fin_two_zmod_two_eq_add`.
* `PaperLib.ReedMuller.sum_val_mul_two_pow_lt`,
  `PaperLib.ReedMuller.finTwoPowEquivFun_splitFinTwoPowEquiv`,
  `PaperLib.ReedMuller.finrank_reedMullerCode_binary`,
  `PaperLib.ReedMuller.reedMullerCode_binary_eq_plotkinSum`,
  `PaperLib.ReedMuller.hammingMinDist_reedMullerCode_binary`,
  `PaperLib.ReedMuller.euclideanDual_reedMullerCode_binary`,
  `PaperLib.ReedMuller.plotkinSum_reedMullerCode_one_two`,
  `PaperLib.ReedMuller.finrank_and_hammingMinDist_reedMullerCode_one_two`.

## References

* M. Plotkin, *Binary codes with specified minimum distance*, IRE Trans. Inform. Theory **6**
  (1960), 445–450, doi:10.1109/TIT.1960.1057584.
* P. Delsarte, J.-M. Goethals, and F. J. MacWilliams, *On generalized Reed–Muller codes and
  their relatives*, Information and Control **16** (1970), no. 5, 403–442,
  doi:10.1016/S0019-9958(70)90214-7.
* F. J. MacWilliams and N. J. A. Sloane, *The Theory of Error-Correcting Codes*, North-Holland
  Mathematical Library **16**, North-Holland, Amsterdam, 1977, ISBN 0-444-85193-3,
  doi:10.1016/S0924-6509(08)X7030-8.
* G. Cohen, I. Honkala, S. Litsyn, and A. Lobstein, *Covering Codes*, North-Holland Mathematical
  Library, North-Holland, Amsterdam, 1997, doi:10.1016/S0924-6509(97)X8001-8.
* W. C. Huffman and V. Pless, *Fundamentals of Error-Correcting Codes*, Cambridge University
  Press, Cambridge, 2003, ISBN 978-0-521-78280-7.
* Dor Elimelech, Hengjia Wei, Moshe Schwartz, *On the Generalized Covering Radii of Reed-Muller
  Codes*, arXiv:2107.09902 (2021) (source licensed under CC BY 4.0).

## Tags

coding theory, Plotkin sum, covering radius, Reed–Muller code
-/

public section

open Function Matrix Set Submodule

namespace PaperLib

namespace LinearMap

section Semiring

variable (R ι A : Type*) [Semiring R] [AddCommMonoid A] [Module R A]

/-- The ambient Plotkin `(u, u + v)` linear map `((ι → A) × (ι → A)) →ₗ[R] (ι ⊕ ι → A)`
sending `(u, v)` to `Sum.elim u (u + v)`. -/
def plotkinArrowMap : ((ι → A) × (ι → A)) →ₗ[R] (ι ⊕ ι → A) where
  toFun p := Sum.elim p.1 (p.1 + p.2)
  map_add' p q := by
    funext x
    cases x <;> simp [add_add_add_comm]
  map_smul' r p := by
    funext x
    cases x <;> simp [smul_add]

/-- Pointwise evaluation of `PaperLib.LinearMap.plotkinArrowMap`. -/
@[simp, grind =]
theorem plotkinArrowMap_apply (p : (ι → A) × (ι → A)) :
    plotkinArrowMap R ι A p = Sum.elim p.1 (p.1 + p.2) := by
  rfl

end Semiring

end LinearMap

namespace LinearEquiv

section Ring

variable (R ι A : Type*) [Ring R] [AddCommGroup A] [Module R A]

/-- The ambient Plotkin `(u, u + v)` linear equivalence `((ι → A) × (ι → A)) ≃ₗ[R] (ι ⊕ ι → A)`
sending `(u, v)` to `Sum.elim u (u + v)` with inverse
`w ↦ (fun i ↦ w (.inl i), fun i ↦ w (.inr i) - w (.inl i))`. -/
def plotkinArrowEquiv : ((ι → A) × (ι → A)) ≃ₗ[R] (ι ⊕ ι → A) where
  toFun p := Sum.elim p.1 (p.1 + p.2)
  invFun w := (fun i ↦ w (.inl i), fun i ↦ w (.inr i) - w (.inl i))
  map_add' p q := by
    funext x
    cases x <;> simp [add_add_add_comm]
  map_smul' r p := by
    funext x
    cases x <;> simp [smul_add]
  left_inv p := by
    ext i <;> simp
  right_inv w := by
    funext x
    cases x <;> simp

/-- Coercing `PaperLib.LinearEquiv.plotkinArrowEquiv` to a linear map recovers
`PaperLib.LinearMap.plotkinArrowMap`. -/
@[simp]
theorem plotkinArrowEquiv_toLinearMap :
    (plotkinArrowEquiv R ι A).toLinearMap = LinearMap.plotkinArrowMap R ι A := by
  rfl

@[simp, grind =]
theorem plotkinArrowEquiv_apply (p : (ι → A) × (ι → A)) :
    plotkinArrowEquiv R ι A p = Sum.elim p.1 (p.1 + p.2) := by
  rfl

@[simp, grind =]
theorem plotkinArrowEquiv_symm_apply (w : ι ⊕ ι → A) :
    (plotkinArrowEquiv R ι A).symm w =
      (fun i ↦ w (.inl i), fun i ↦ w (.inr i) - w (.inl i)) := by
  rfl

end Ring

end LinearEquiv

namespace Submodule

/-! ### Definition, membership, lattice properties, and linear isomorphism -/

section Semiring

variable {R A ι : Type*} [Semiring R] [AddCommMonoid A] [Module R A]

/-- The Plotkin `(u, u + v)` sum $C_1 \boxplus_{\mathrm{P}} C_2 \le A^{\iota \oplus \iota}$ of two
linear codes `C₁ C₂ : Submodule R (ι → A)`, defined as the image of `C₁.prod C₂` under
`PaperLib.LinearMap.plotkinArrowMap`. -/
def plotkinSum (C₁ C₂ : Submodule R (ι → A)) : Submodule R (ι ⊕ ι → A) :=
  (C₁.prod C₂).map (LinearMap.plotkinArrowMap R ι A)

/-- Definitional expansion of `PaperLib.Submodule.plotkinSum` as the image of `C₁.prod C₂` under
`PaperLib.LinearMap.plotkinArrowMap`. -/
theorem plotkinSum_def (C₁ C₂ : Submodule R (ι → A)) :
    plotkinSum C₁ C₂ = (C₁.prod C₂).map (LinearMap.plotkinArrowMap R ι A) := by
  rfl

/-- Existential `(u, u + v)` characterization of membership in `plotkinSum C₁ C₂`. -/
theorem mem_plotkinSum_iff_exists {C₁ C₂ : Submodule R (ι → A)} {w : ι ⊕ ι → A} :
    w ∈ plotkinSum C₁ C₂ ↔ ∃ u ∈ C₁, ∃ v ∈ C₂, w = Sum.elim u (u + v) := by
  rw [plotkinSum_def, Submodule.mem_map]
  constructor
  · rintro ⟨⟨u, v⟩, huv, rfl⟩
    rw [Submodule.mem_prod] at huv
    exact ⟨u, huv.1, v, huv.2, rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨(u, v), Submodule.mem_prod.mpr ⟨hu, hv⟩, rfl⟩

/-- For `u ∈ C₁` and `v ∈ C₂`, the Plotkin codeword `Sum.elim u (u + v)` belongs to
`plotkinSum C₁ C₂`. -/
theorem sumElim_mem_plotkinSum {C₁ C₂ : Submodule R (ι → A)} {u v : ι → A}
    (hu : u ∈ C₁) (hv : v ∈ C₂) : Sum.elim u (u + v) ∈ plotkinSum C₁ C₂ :=
  mem_plotkinSum_iff_exists.mpr ⟨u, hu, v, hv, rfl⟩

/-- Repeating a codeword `u ∈ C₁` on both coordinate blocks gives a codeword of
`plotkinSum C₁ C₂`. -/
theorem sumElim_self_mem_plotkinSum {C₁ : Submodule R (ι → A)} (C₂ : Submodule R (ι → A))
    {u : ι → A} (hu : u ∈ C₁) : Sum.elim u u ∈ plotkinSum C₁ C₂ := by
  simpa using sumElim_mem_plotkinSum hu C₂.zero_mem

/-- Extending a codeword `v ∈ C₂` by zeros on the left coordinate block gives a codeword of
`plotkinSum C₁ C₂`. -/
theorem sumElim_zero_left_mem_plotkinSum (C₁ : Submodule R (ι → A))
    {C₂ : Submodule R (ι → A)} {v : ι → A} (hv : v ∈ C₂) :
    Sum.elim (0 : ι → A) v ∈ plotkinSum C₁ C₂ := by
  simpa using sumElim_mem_plotkinSum C₁.zero_mem hv

/-- The Plotkin sum is monotone in both constituent codes. -/
@[gcongr]
theorem plotkinSum_mono {C₁ C₁' C₂ C₂' : Submodule R (ι → A)}
    (h₁ : C₁ ≤ C₁') (h₂ : C₂ ≤ C₂') : plotkinSum C₁ C₂ ≤ plotkinSum C₁' C₂' :=
  map_mono (Submodule.prod_mono h₁ h₂)

/-- Inclusion between Plotkin sums holds if and only if both constituent codes satisfy the
corresponding inclusions. -/
theorem plotkinSum_le_plotkinSum_iff {C₁ C₁' C₂ C₂' : Submodule R (ι → A)} :
    plotkinSum C₁ C₂ ≤ plotkinSum C₁' C₂' ↔ C₁ ≤ C₁' ∧ C₂ ≤ C₂' := by
  refine ⟨fun h ↦ ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩, fun h ↦ plotkinSum_mono h.1 h.2⟩
  · obtain ⟨u', hu', _, _, heq⟩ :=
      mem_plotkinSum_iff_exists.mp (h (sumElim_self_mem_plotkinSum C₂ hu))
    have hu_eq : u = u' := funext fun i ↦ congrFun heq (.inl i)
    rwa [hu_eq]
  · obtain ⟨u', _, v', hv', heq⟩ :=
      mem_plotkinSum_iff_exists.mp (h (sumElim_zero_left_mem_plotkinSum C₁ hv))
    have hu'0 : (0 : ι → A) = u' := funext fun i ↦ congrFun heq (.inl i)
    have hv_eq : v = u' + v' := funext fun i ↦ congrFun heq (.inr i)
    rw [← hu'0, zero_add] at hv_eq
    rwa [hv_eq]

/-- Two Plotkin sums coincide if and only if both constituent codes coincide. -/
theorem plotkinSum_inj {C₁ C₁' C₂ C₂' : Submodule R (ι → A)} :
    plotkinSum C₁ C₂ = plotkinSum C₁' C₂' ↔ C₁ = C₁' ∧ C₂ = C₂' := by
  simp only [le_antisymm_iff, plotkinSum_le_plotkinSum_iff]
  tauto

/-- The Plotkin sum of two zero codes is the zero code. -/
@[simp]
theorem bot_plotkinSum_bot :
    plotkinSum (⊥ : Submodule R (ι → A)) (⊥ : Submodule R (ι → A)) = ⊥ := by
  ext w
  rw [mem_plotkinSum_iff_exists]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    rw [mem_bot] at hu hv
    subst hu hv
    funext x
    cases x <;> simp
  · intro hw
    rw [mem_bot] at hw
    subst hw
    refine ⟨0, zero_mem _, 0, zero_mem _, ?_⟩
    funext x
    cases x <;> simp

/-- A Plotkin sum equals `⊥` if and only if both constituent codes equal `⊥`. -/
theorem plotkinSum_eq_bot_iff {C₁ C₂ : Submodule R (ι → A)} :
    plotkinSum C₁ C₂ = ⊥ ↔ C₁ = ⊥ ∧ C₂ = ⊥ := by
  rw [← bot_plotkinSum_bot, plotkinSum_inj]

/-- Applying the same coordinate equivalence to both blocks of a Plotkin sum relabels each
constituent code along that equivalence. -/
@[simp]
theorem map_plotkinSum_sumCongr {κ : Type*} (C₁ C₂ : Submodule R (ι → A)) (e : κ ≃ ι) :
    (plotkinSum C₁ C₂).map (LinearEquiv.funCongrLeft R A (e.sumCongr e)).toLinearMap =
      plotkinSum (C₁.map (LinearEquiv.funCongrLeft R A e).toLinearMap)
        (C₂.map (LinearEquiv.funCongrLeft R A e).toLinearMap) := by
  ext w
  rw [mem_map_equiv, mem_plotkinSum_iff_exists, mem_plotkinSum_iff_exists]
  constructor
  · rintro ⟨u, hu, v, hv, hw⟩
    refine ⟨(LinearEquiv.funCongrLeft R A e) u, ⟨u, hu, rfl⟩,
      (LinearEquiv.funCongrLeft R A e) v, ⟨v, hv, rfl⟩, ?_⟩
    funext z
    have hz := congrFun hw (e.sumCongr e z)
    cases z with
    | inl k =>
      simpa [LinearEquiv.funCongrLeft_symm, LinearEquiv.funCongrLeft_apply] using hz
    | inr k =>
      simpa [LinearEquiv.funCongrLeft_symm, LinearEquiv.funCongrLeft_apply] using hz
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    refine ⟨u, hu, v, hv, ?_⟩
    funext z
    cases z with
    | inl i => simp [LinearEquiv.funCongrLeft_symm, LinearEquiv.funCongrLeft_apply]
    | inr i => simp [LinearEquiv.funCongrLeft_symm, LinearEquiv.funCongrLeft_apply]

/-- Scalar-extension compatibility of `PaperLib.Submodule.plotkinSum`: transporting codewords
coordinatewise along a semiring homomorphism `σ : R →+* S` and taking `S`-linear spans commutes
with `plotkinSum`. -/
theorem span_image_comp_plotkinSum {S : Type*} [Semiring S] (σ : R →+* S)
    (C₁ C₂ : Submodule R (ι → R)) :
    span S ((fun w : ι ⊕ ι → R ↦ σ ∘ w) '' (plotkinSum C₁ C₂ : Set (ι ⊕ ι → R))) =
      plotkinSum (span S ((fun u : ι → R ↦ σ ∘ u) '' (C₁ : Set (ι → R))))
        (span S ((fun v : ι → R ↦ σ ∘ v) '' (C₂ : Set (ι → R)))) := by
  let L := span S ((fun w : ι ⊕ ι → R ↦ σ ∘ w) '' (plotkinSum C₁ C₂ : Set (ι ⊕ ι → R)))
  apply le_antisymm
  · refine span_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_plotkinSum_iff_exists.mp hw
    have hcomp : σ ∘ Sum.elim u (u + v) = Sum.elim (σ ∘ u) ((σ ∘ u) + (σ ∘ v)) := by
      funext x
      cases x <;> simp
    dsimp only
    rw [hcomp]
    exact sumElim_mem_plotkinSum (subset_span ⟨u, hu, rfl⟩) (subset_span ⟨v, hv, rfl⟩)
  · intro w hw
    obtain ⟨u', hu', v', hv', rfl⟩ := mem_plotkinSum_iff_exists.mp hw
    have hsplit : Sum.elim u' (u' + v') = Sum.elim u' u' + Sum.elim (0 : ι → S) v' := by
      funext x
      cases x <;> simp
    rw [hsplit]
    refine L.add_mem ?_ ?_
    · refine span_induction (p := fun x _ ↦ Sum.elim x x ∈ L) (fun _ h ↦ ?_) (by
          have h0 : Sum.elim (0 : ι → S) (0 : ι → S) = 0 := by funext x; cases x <;> rfl
          rw [h0]; exact L.zero_mem)
        (fun x y _ _ hx hy ↦ by
          have hadd : Sum.elim (x + y) (x + y) = Sum.elim x x + Sum.elim y y := by
            funext z; cases z <;> rfl
          rw [hadd]; exact L.add_mem hx hy)
        (fun c x _ hx ↦ by
          have hsmul : Sum.elim (c • x) (c • x) = c • Sum.elim x x := by
            funext z; cases z <;> rfl
          rw [hsmul]; exact L.smul_mem c hx) hu'
      rcases h with ⟨u, hu, rfl⟩
      have heq : Sum.elim (σ ∘ u) (σ ∘ u) = σ ∘ Sum.elim u u := by funext z; cases z <;> rfl
      rw [heq]
      exact subset_span ⟨Sum.elim u u, sumElim_self_mem_plotkinSum C₂ hu, rfl⟩
    · refine span_induction (p := fun x _ ↦ Sum.elim (0 : ι → S) x ∈ L) (fun _ h ↦ ?_) (by
          have h0 : Sum.elim (0 : ι → S) (0 : ι → S) = 0 := by funext x; cases x <;> rfl
          rw [h0]; exact L.zero_mem)
        (fun x y _ _ hx hy ↦ by
          have hadd : Sum.elim (0 : ι → S) (x + y) =
              Sum.elim (0 : ι → S) x + Sum.elim (0 : ι → S) y := by
            funext z; cases z <;> simp
          rw [hadd]; exact L.add_mem hx hy)
        (fun c x _ hx ↦ by
          have hsmul : Sum.elim (0 : ι → S) (c • x) = c • Sum.elim (0 : ι → S) x := by
            funext z; cases z <;> simp
          rw [hsmul]; exact L.smul_mem c hx) hv'
      rcases h with ⟨v, hv, rfl⟩
      have heq : Sum.elim (0 : ι → S) (σ ∘ v) = σ ∘ Sum.elim (0 : ι → R) v := by
        funext z; cases z <;> simp
      rw [heq]
      exact subset_span ⟨Sum.elim 0 v, sumElim_zero_left_mem_plotkinSum C₁ hv, rfl⟩

end Semiring

section Ring

variable {R A ι : Type*} [Ring R] [AddCommGroup A] [Module R A]

/-- A word `w : ι ⊕ ι → A` belongs to `plotkinSum C₁ C₂` if and only if its left block belongs to
`C₁` and the difference between its right and left blocks belongs to `C₂`. -/
@[grind =]
theorem mem_plotkinSum_iff {C₁ C₂ : Submodule R (ι → A)} {w : ι ⊕ ι → A} :
    w ∈ plotkinSum C₁ C₂ ↔
      (fun i ↦ w (.inl i)) ∈ C₁ ∧ (fun i ↦ w (.inr i) - w (.inl i)) ∈ C₂ := by
  rw [plotkinSum_def, ← LinearEquiv.plotkinArrowEquiv_toLinearMap, mem_map_equiv,
    LinearEquiv.plotkinArrowEquiv_symm_apply, Submodule.mem_prod]

/-- Block-wise characterization of membership of `Sum.elim x y` in `plotkinSum C₁ C₂`. -/
theorem sumElim_mem_plotkinSum_iff {C₁ C₂ : Submodule R (ι → A)} {x y : ι → A} :
    Sum.elim x y ∈ plotkinSum C₁ C₂ ↔ x ∈ C₁ ∧ y - x ∈ C₂ := by
  rw [mem_plotkinSum_iff]
  rfl

/-- The Plotkin sum of two full word spaces is the full word space. -/
@[simp]
theorem top_plotkinSum_top :
    plotkinSum (⊤ : Submodule R (ι → A)) (⊤ : Submodule R (ι → A)) = ⊤ := by
  ext w
  simp [mem_plotkinSum_iff]

/-- **Plotkin linear isomorphism**: `plotkinSum C₁ C₂` is `R`-linearly equivalent to `C₁ × C₂` via
`w ↦ (w ∘ Sum.inl, w ∘ Sum.inr - w ∘ Sum.inl)` with inverse `(u, v) ↦ Sum.elim u (u + v)`. -/
def plotkinSumEquivProd (C₁ C₂ : Submodule R (ι → A)) :
    plotkinSum C₁ C₂ ≃ₗ[R] C₁ × C₂ where
  toFun w :=
    (⟨fun i ↦ w.val (.inl i), (mem_plotkinSum_iff.mp w.property).1⟩,
      ⟨fun i ↦ w.val (.inr i) - w.val (.inl i), (mem_plotkinSum_iff.mp w.property).2⟩)
  invFun p := ⟨Sum.elim p.1.val (p.1.val +
      p.2.val), sumElim_mem_plotkinSum p.1.property p.2.property⟩
  map_add' w₁ w₂ := by
    ext i <;> simp [add_sub_add_comm]
  map_smul' r w := by
    ext i <;> simp [smul_sub]
  left_inv w := by
    ext x
    cases x <;> simp
  right_inv p := by
    ext i <;> simp

@[simp, grind =]
theorem plotkinSumEquivProd_apply_fst (C₁ C₂ : Submodule R (ι → A)) (w : plotkinSum C₁ C₂) :
    ((plotkinSumEquivProd C₁ C₂ w).1 : ι → A) = fun i ↦ (w : ι ⊕ ι → A) (.inl i) := by
  rfl

@[simp, grind =]
theorem plotkinSumEquivProd_apply_snd (C₁ C₂ : Submodule R (ι → A)) (w : plotkinSum C₁ C₂) :
    ((plotkinSumEquivProd C₁ C₂ w).2 : ι → A) =
      fun i ↦ (w : ι ⊕ ι → A) (.inr i) - (w : ι ⊕ ι → A) (.inl i) := by
  rfl

@[simp, grind =]
theorem plotkinSumEquivProd_symm_apply (C₁ C₂ : Submodule R (ι → A)) (p : C₁ × C₂) :
    ((plotkinSumEquivProd C₁ C₂).symm p : ι ⊕ ι → A) =
      Sum.elim (p.1 : ι → A) ((p.1 : ι → A) + (p.2 : ι → A)) := by
  rfl

/-- Left block evaluation of `(plotkinSumEquivProd C₁ C₂).symm (u, v)`. -/
theorem plotkinSumEquivProd_symm_apply_inl (C₁ C₂ : Submodule R (ι → A)) (u : C₁) (v : C₂)
    (i : ι) :
    ((plotkinSumEquivProd C₁ C₂).symm (u, v) : ι ⊕ ι → A) (.inl i) = (u : ι → A) i := by
  rfl

/-- Right block evaluation of `(plotkinSumEquivProd C₁ C₂).symm (u, v)`. -/
theorem plotkinSumEquivProd_symm_apply_inr (C₁ C₂ : Submodule R (ι → A)) (u : C₁) (v : C₂)
    (i : ι) :
    ((plotkinSumEquivProd C₁ C₂).symm (u, v) : ι ⊕ ι → A) (.inr i) =
      (u : ι → A) i + (v : ι → A) i := by
  rfl

/-- The cardinality of a Plotkin sum is the product of the cardinalities of its constituent
codes. -/
@[simp↓]
theorem natCard_plotkinSum (C₁ C₂ : Submodule R (ι → A)) :
    Nat.card (plotkinSum C₁ C₂) = Nat.card C₁ * Nat.card C₂ := by
  rw [Nat.card_congr (plotkinSumEquivProd C₁ C₂).toEquiv, Nat.card_prod]

end Ring

section Finrank

variable {R A ι : Type*} [Ring R] [StrongRankCondition R] [AddCommGroup A] [Module R A]

/-- The `finrank` of a Plotkin sum is the sum of the `finrank`s of its constituent codes. -/
@[simp]
theorem finrank_plotkinSum (C₁ C₂ : Submodule R (ι → A))
    [Module.Free R C₁] [Module.Free R C₂] [Module.Finite R C₁] [Module.Finite R C₂] :
    Module.finrank R (plotkinSum C₁ C₂) = Module.finrank R C₁ + Module.finrank R C₂ := by
  rw [(plotkinSumEquivProd C₁ C₂).finrank_eq, Module.finrank_prod]

end Finrank

/-! ### Euclidean dual of a Plotkin sum -/

section EuclideanDual

variable {R ι : Type*} [CommRing R] [Fintype ι]

/-- **Euclidean dual membership of a Plotkin sum**: a word `w : ι ⊕ ι → R` belongs to
`(plotkinSum C₁ C₂).euclideanDual` if and only if `fun i ↦ w (.inl i) + w (.inr i)` belongs to
`C₁.euclideanDual` and `fun i ↦ w (.inr i)` belongs to `C₂.euclideanDual`. -/
theorem mem_euclideanDual_plotkinSum_iff {C₁ C₂ : Submodule R (ι → R)} {w : ι ⊕ ι → R} :
    w ∈ (plotkinSum C₁ C₂).euclideanDual ↔
      (fun i ↦ w (.inl i) + w (.inr i)) ∈ C₁.euclideanDual ∧
        (fun i ↦ w (.inr i)) ∈ C₂.euclideanDual := by
  have hdot (x y : ι ⊕ ι → R) : x ⬝ᵥ y =
      (fun i ↦ x (.inl i)) ⬝ᵥ (fun i ↦ y (.inl i)) +
        (fun i ↦ x (.inr i)) ⬝ᵥ (fun i ↦ y (.inr i)) := by
    rw [← sumElim_dotProduct_sumElim]
    congr <;> exact (Sum.elim_comp_inl_inr _).symm
  rw [mem_euclideanDual, mem_euclideanDual, mem_euclideanDual]
  constructor
  · intro hw
    refine ⟨fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · have h := hw (Sum.elim u u) (sumElim_self_mem_plotkinSum C₂ hu)
      rw [hdot] at h
      change (u ⬝ᵥ fun i ↦ w (.inl i)) + (u ⬝ᵥ fun i ↦ w (.inr i)) = 0 at h
      change u ⬝ᵥ ((fun i ↦ w (.inl i)) + fun i ↦ w (.inr i)) = 0
      rwa [dotProduct_add]
    · have h := hw (Sum.elim 0 v) (sumElim_zero_left_mem_plotkinSum C₁ hv)
      simpa [hdot] using h
  · rintro ⟨h₁, h₂⟩ z hz
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_plotkinSum_iff_exists.mp hz
    rw [hdot]
    change (u ⬝ᵥ fun i ↦ w (.inl i)) + ((u + v) ⬝ᵥ fun i ↦ w (.inr i)) = 0
    rw [add_dotProduct, ← add_assoc, ← dotProduct_add]
    change (u ⬝ᵥ fun i ↦ w (.inl i) + w (.inr i)) + (v ⬝ᵥ fun i ↦ w (.inr i)) = 0
    rw [h₁ u hu, h₂ v hv, add_zero]

/-- Negating the first coordinate block and swapping the two coordinate blocks maps
`(plotkinSum C₁ C₂).euclideanDual` onto `plotkinSum C₂.euclideanDual C₁.euclideanDual`. -/
theorem map_signedEquiv_euclideanDual_plotkinSum (C₁ C₂ : Submodule R (ι → R)) :
    ((plotkinSum C₁ C₂).euclideanDual).map
        (TauCeti.signedEquiv (Sum.elim (-1 : ι → ℤˣ) (1 : ι → ℤˣ))
          (Equiv.sumComm ι ι)).toLinearMap =
      plotkinSum C₂.euclideanDual C₁.euclideanDual := by
  ext z
  rw [mem_map_equiv, mem_euclideanDual_plotkinSum_iff, mem_plotkinSum_iff]
  let f :=
    TauCeti.signedEquiv (R := R) (Sum.elim (-1 : ι → ℤˣ) (1 : ι → ℤˣ)) (Equiv.sumComm ι ι)
  have hinl (i : ι) : f.symm z (.inl i) = -z (.inr i) := by
    have h := congrFun (f.apply_symm_apply z) (.inr i)
    simp only [f, TauCeti.signedEquiv_apply, Equiv.sumComm_symm, Equiv.sumComm_apply,
      Sum.swap_inr, Sum.elim_inl, Pi.neg_apply, Pi.one_apply, Units.val_neg, Units.val_one,
      Int.cast_neg, Int.cast_one, neg_one_mul] at h
    exact neg_eq_iff_eq_neg.mp h
  have hinr (i : ι) : f.symm z (.inr i) = z (.inl i) := by
    have h := congrFun (f.apply_symm_apply z) (.inl i)
    simp [f, TauCeti.signedEquiv_apply]
  have hcomb : (fun i ↦ f.symm z (.inl i) + f.symm z (.inr i)) =
      -(fun i ↦ z (.inr i) - z (.inl i)) := by
    funext i
    rw [hinl i, hinr i, Pi.neg_apply]
    ring
  have hinr' : (fun i ↦ f.symm z (.inr i)) = fun i ↦ z (.inl i) := funext hinr
  change (fun i ↦ f.symm z (.inl i) + f.symm z (.inr i)) ∈ C₁.euclideanDual ∧
      (fun i ↦ f.symm z (.inr i)) ∈ C₂.euclideanDual ↔ _
  rw [hcomb, hinr', neg_mem_iff]
  exact and_comm

/-- **Signed-block linear isomorphism for the Euclidean dual of a Plotkin sum**: sending
`w = (a, b)` to `(b, -a)` gives an `R`-linear isomorphism
`(plotkinSum C₁ C₂).euclideanDual ≃ₗ[R] plotkinSum C₂.euclideanDual C₁.euclideanDual`. -/
def euclideanDualPlotkinSumEquiv (C₁ C₂ : Submodule R (ι → R)) :
    (plotkinSum C₁ C₂).euclideanDual ≃ₗ[R] plotkinSum C₂.euclideanDual C₁.euclideanDual where
  toFun w :=
    ⟨Sum.elim (fun i ↦ w.val (.inr i)) (fun i ↦ -w.val (.inl i)), by
      obtain ⟨h₁, h₂⟩ := mem_euclideanDual_plotkinSum_iff.mp w.property
      rw [sumElim_mem_plotkinSum_iff]
      refine ⟨h₂, ?_⟩
      have hneg : ((fun i ↦ -w.val (.inl i)) - fun i ↦ w.val (.inr i)) =
          -(fun i ↦ w.val (.inl i) + w.val (.inr i)) := by
        funext i
        simp [sub_eq_add_neg, add_comm]
      rw [hneg, neg_mem_iff]
      exact h₁⟩
  invFun z :=
    ⟨Sum.elim (fun i ↦ -z.val (.inr i)) (fun i ↦ z.val (.inl i)), by
      obtain ⟨h₂, h₁⟩ := mem_plotkinSum_iff.mp z.property
      rw [mem_euclideanDual_plotkinSum_iff]
      simp only [Sum.elim_inl, Sum.elim_inr]
      refine ⟨?_, h₂⟩
      have hneg : (fun i ↦ -z.val (.inr i) + z.val (.inl i)) =
          -(fun i ↦ z.val (.inr i) - z.val (.inl i)) := by
        funext i
        rw [Pi.neg_apply]
        ring
      rw [hneg, neg_mem_iff]
      exact h₁⟩
  map_add' w₁ w₂ := by
    ext x
    cases x with
    | inl i => rfl
    | inr i => exact neg_add (w₁.val (.inl i)) (w₂.val (.inl i))
  map_smul' r w := by
    ext x
    cases x <;> simp
  left_inv w := by
    ext x
    cases x <;> simp
  right_inv z := by
    ext x
    cases x <;> simp

@[simp, grind =]
theorem coe_euclideanDualPlotkinSumEquiv_apply (C₁ C₂ : Submodule R (ι → R))
    (w : (plotkinSum C₁ C₂).euclideanDual) :
    (euclideanDualPlotkinSumEquiv C₁ C₂ w : ι ⊕ ι → R) =
      Sum.elim (fun i ↦ (w : ι ⊕ ι → R) (.inr i)) (fun i ↦ -(w : ι ⊕ ι → R) (.inl i)) := by
  rfl

@[simp, grind =]
theorem coe_euclideanDualPlotkinSumEquiv_symm_apply (C₁ C₂ : Submodule R (ι → R))
    (z : plotkinSum C₂.euclideanDual C₁.euclideanDual) :
    ((euclideanDualPlotkinSumEquiv C₁ C₂).symm z : ι ⊕ ι → R) =
      Sum.elim (fun i ↦ -(z : ι ⊕ ι → R) (.inr i)) (fun i ↦ (z : ι ⊕ ι → R) (.inl i)) := by
  rfl

end EuclideanDual

end Submodule

namespace CodingTheory

open PaperLib.Submodule TauCeti

/-! ### Minimum Hamming distance of Plotkin sums -/

section MinimumDistance

variable {R A ι : Type*} [Ring R] [AddCommGroup A] [Module R A] [Fintype ι] [DecidableEq A]

/-- **Minimum distance of a Plotkin sum**: for nonzero linear codes `C₁` and `C₂`,
`d_H(C₁ ⊞_P C₂) = min (2 d_H(C₁)) (d_H(C₂))`. -/
@[simp]
theorem hammingMinDist_plotkinSum {C₁ C₂ : Submodule R (ι → A)} (h₁ : C₁ ≠ ⊥) (h₂ : C₂ ≠ ⊥) :
    (plotkinSum C₁ C₂ : Set (ι ⊕ ι → A)).hammingMinDist =
      min (2 * (C₁ : Set (ι → A)).hammingMinDist) (C₂ : Set (ι → A)).hammingMinDist := by
  have h₁_add : C₁.toAddSubgroup ≠ ⊥ := fun h ↦ h₁ (Submodule.toAddSubgroup_injective h)
  have h₂_add : C₂.toAddSubgroup ≠ ⊥ := fun h ↦ h₂ (Submodule.toAddSubgroup_injective h)
  obtain ⟨u₀, hu₀, hu₀_ne, hu₀_wt⟩ := Set.exists_hammingNorm_eq_hammingMinDist h₁_add
  obtain ⟨v₀, hv₀, hv₀_ne, hv₀_wt⟩ := Set.exists_hammingNorm_eq_hammingMinDist h₂_add
  rw [Submodule.coe_toAddSubgroup] at hu₀_wt hv₀_wt
  have hu_mem : Sum.elim u₀ u₀ ∈ plotkinSum C₁ C₂ := sumElim_self_mem_plotkinSum C₂ hu₀
  have hv_mem : Sum.elim (0 : ι → A) v₀ ∈ plotkinSum C₁ C₂ :=
    sumElim_zero_left_mem_plotkinSum C₁ hv₀
  have hu_ne : Sum.elim u₀ u₀ ≠ (0 : ι ⊕ ι → A) := fun h ↦
    hu₀_ne (funext fun i ↦ congrFun h (.inl i))
  have hv_ne : Sum.elim (0 : ι → A) v₀ ≠ (0 : ι ⊕ ι → A) := fun h ↦
    hv₀_ne (funext fun i ↦ congrFun h (.inr i))
  have hP_add : (plotkinSum C₁ C₂).toAddSubgroup ≠ ⊥ := fun h ↦
    hu_ne (AddSubgroup.mem_bot.mp
      (h ▸ (hu_mem : Sum.elim u₀ u₀ ∈ (plotkinSum C₁ C₂).toAddSubgroup)))
  apply le_antisymm
  · refine le_min ?_ ?_
    · have hle := Set.hammingMinDist_le_hammingNorm (plotkinSum C₁ C₂).zero_mem hu_mem hu_ne
      simpa only [hammingNorm_sumElim, ← two_mul, hu₀_wt] using hle
    · have hle := Set.hammingMinDist_le_hammingNorm (plotkinSum C₁ C₂).zero_mem hv_mem hv_ne
      simpa only [hammingNorm_sumElim, hammingNorm_zero, zero_add, hv₀_wt] using hle
  · rw [← Submodule.coe_toAddSubgroup (plotkinSum C₁ C₂)]
    refine (Set.le_hammingMinDist_iff_hammingNorm hP_add).mpr fun w hw hw_ne ↦ ?_
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_plotkinSum_iff_exists.mp hw
    rw [hammingNorm_sumElim]
    by_cases hv0 : v = 0
    · subst hv0
      rw [add_zero, ← two_mul]
      have hu0 : u ≠ 0 := fun h ↦ hw_ne (by subst h; funext x; cases x <;> simp)
      exact (min_le_left _ _).trans
        (Nat.mul_le_mul_left 2 (Set.hammingMinDist_le_hammingNorm C₁.zero_mem hu hu0))
    · have htri : hammingNorm v ≤ hammingNorm u + hammingNorm (u + v) := by
        have hv_eq : v = -u + (u + v) := by abel
        calc
          hammingNorm v = hammingNorm (-u + (u + v)) := congrArg hammingNorm hv_eq
          _ ≤ hammingNorm (-u) + hammingNorm (u + v) := hammingNorm_add_le (-u) (u + v)
          _ = hammingNorm u + hammingNorm (u + v) := by rw [hammingNorm_neg]
      exact (min_le_right _ _).trans
        ((Set.hammingMinDist_le_hammingNorm C₂.zero_mem hv hv0).trans htri)

/-- Left zero-summand boundary formula for the minimum distance of a Plotkin sum:
`d_H(⊥ ⊞_P C₂) = d_H(C₂)`. -/
@[simp]
theorem hammingMinDist_bot_plotkinSum (C₂ : Submodule R (ι → A)) :
    (plotkinSum (⊥ : Submodule R (ι → A)) C₂ : Set (ι ⊕ ι → A)).hammingMinDist =
      (C₂ : Set (ι → A)).hammingMinDist := by
  have hset : (plotkinSum (⊥ : Submodule R (ι → A)) C₂ : Set (ι ⊕ ι → A)) =
      (fun v : ι → A ↦ Sum.elim (0 : ι → A) v) '' (C₂ : Set (ι → A)) := by
    ext w
    constructor
    · intro hw
      obtain ⟨hu, hv⟩ := mem_plotkinSum_iff.mp hw
      have hu0 : (fun i ↦ w (.inl i)) = 0 := (Submodule.mem_bot R).mp hu
      refine ⟨fun i ↦ w (.inr i), ?_, ?_⟩
      · change ((fun i ↦ w (.inr i)) - fun i ↦ w (.inl i)) ∈ C₂ at hv
        rwa [hu0, sub_zero] at hv
      · funext x
        cases x with
        | inl i => exact (congrFun hu0 i).symm
        | inr i => rfl
    · rintro ⟨v, hv, rfl⟩
      exact sumElim_zero_left_mem_plotkinSum _ hv
  rw [hset]
  exact Set.hammingMinDist_image _ fun x _ y _ _ ↦ by simp [hammingDist_sumElim]

/-- Right zero-summand boundary formula for the minimum distance of a Plotkin sum:
`d_H(C₁ ⊞_P ⊥) = 2 d_H(C₁)`. -/
@[simp]
theorem hammingMinDist_plotkinSum_bot (C₁ : Submodule R (ι → A)) :
    (plotkinSum C₁ (⊥ : Submodule R (ι → A)) : Set (ι ⊕ ι → A)).hammingMinDist =
      2 * (C₁ : Set (ι → A)).hammingMinDist := by
  by_cases h₁ : C₁ = ⊥
  · subst h₁
    simp
  · have h₁_add : C₁.toAddSubgroup ≠ ⊥ := fun h ↦ h₁ (Submodule.toAddSubgroup_injective h)
    obtain ⟨u₀, hu₀, hu₀_ne, hu₀_wt⟩ := Set.exists_hammingNorm_eq_hammingMinDist h₁_add
    rw [Submodule.coe_toAddSubgroup] at hu₀_wt
    have hu_mem : Sum.elim u₀ u₀ ∈ plotkinSum C₁ (⊥ : Submodule R (ι → A)) :=
      sumElim_self_mem_plotkinSum ⊥ hu₀
    have hu_ne : Sum.elim u₀ u₀ ≠ (0 : ι ⊕ ι → A) := fun h ↦
      hu₀_ne (funext fun i ↦ congrFun h (.inl i))
    have hP_add : (plotkinSum C₁ (⊥ : Submodule R (ι → A))).toAddSubgroup ≠ ⊥ := fun h ↦
      hu_ne (AddSubgroup.mem_bot.mp
        (h ▸ (hu_mem : Sum.elim u₀ u₀ ∈ (plotkinSum C₁ (⊥ : Submodule R (ι → A))).toAddSubgroup)))
    apply le_antisymm
    · have hle := Set.hammingMinDist_le_hammingNorm
        (plotkinSum C₁ (⊥ : Submodule R (ι → A))).zero_mem hu_mem hu_ne
      simpa only [hammingNorm_sumElim, ← two_mul, hu₀_wt] using hle
    · rw [← Submodule.coe_toAddSubgroup (plotkinSum C₁ (⊥ : Submodule R (ι → A)))]
      refine (Set.le_hammingMinDist_iff_hammingNorm hP_add).mpr fun w hw hw_ne ↦ ?_
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_plotkinSum_iff_exists.mp hw
      have hv0 : v = 0 := (Submodule.mem_bot R).mp hv
      subst hv0
      rw [add_zero, hammingNorm_sumElim, ← two_mul]
      have hu0 : u ≠ 0 := fun h ↦ hw_ne (by subst h; funext x; cases x <;> simp)
      exact Nat.mul_le_mul_left 2 (Set.hammingMinDist_le_hammingNorm C₁.zero_mem hu hu0)

end MinimumDistance

/-! ### Monomial and characteristic-`2` permutation duality of Plotkin sums -/

section Duality

/-- Over any commutative ring, the Euclidean dual of `plotkinSum C₁ C₂` is monomially equivalent
to `plotkinSum C₂.euclideanDual C₁.euclideanDual`. -/
theorem isMonomialEquivalent_euclideanDual_plotkinSum {R ι : Type*} [CommRing R] [Fintype ι]
    (C₁ C₂ : Submodule R (ι → R)) :
    IsMonomialEquivalent (plotkinSum C₁ C₂).euclideanDual
      (plotkinSum C₂.euclideanDual C₁.euclideanDual) := by
  refine isMonomialEquivalent_iff.mpr
    ⟨Sum.elim (-1 : ι → Rˣ) (1 : ι → Rˣ), Equiv.sumComm ι ι, ?_⟩
  rw [monomialEquiv_eq_signedEquiv_of_intUnits _ _ (Sum.elim (-1 : ι → ℤˣ) (1 : ι → ℤˣ))
    (fun x ↦ by cases x <;> simp)]
  exact map_signedEquiv_euclideanDual_plotkinSum C₁ C₂

section CharTwo

variable {F ι : Type*} [Field F] [CharP F 2] [Fintype ι]

/-- **Characteristic-`2` Euclidean dual of a Plotkin sum**: swapping the two coordinate blocks via
`Equiv.sumComm ι ι` identifies `(plotkinSum C₁ C₂).euclideanDual` directly with
`plotkinSum C₂.euclideanDual C₁.euclideanDual`. -/
@[simp]
theorem reindex_euclideanDual_plotkinSum_sumComm (C₁ C₂ : LinearCode F ι) :
    reindex (plotkinSum C₁ C₂).euclideanDual (Equiv.sumComm ι ι) =
      plotkinSum C₂.euclideanDual C₁.euclideanDual := by
  ext z
  rw [reindex_def, Submodule.mem_map_equiv, LinearEquiv.funCongrLeft_symm, Equiv.sumComm_symm,
    mem_euclideanDual_plotkinSum_iff, mem_plotkinSum_iff]
  have hsub : (fun i ↦ z (.inr i) + z (.inl i)) = fun i ↦ z (.inr i) - z (.inl i) :=
    funext fun i ↦ (CharTwo.sub_eq_add (z (.inr i)) (z (.inl i))).symm
  simpa only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply, Equiv.sumComm_apply,
    Sum.swap_inl, Sum.swap_inr, hsub] using and_comm

/-- Equivalent solved form of `reindex_euclideanDual_plotkinSum_sumComm` expressing
`(plotkinSum C₁ C₂).euclideanDual` as the block-swapped Plotkin sum of the Euclidean duals. -/
theorem euclideanDual_plotkinSum_eq_reindex_sumComm (C₁ C₂ : LinearCode F ι) :
    (plotkinSum C₁ C₂).euclideanDual =
      reindex (plotkinSum C₂.euclideanDual C₁.euclideanDual) (Equiv.sumComm ι ι) := by
  have hcomm : (Equiv.sumComm ι ι).trans (Equiv.sumComm ι ι) = Equiv.refl (ι ⊕ ι) := by
    ext x
    cases x <;> rfl
  rw [← reindex_euclideanDual_plotkinSum_sumComm C₁ C₂, reindex_reindex, hcomm, reindex_refl]

/-- In characteristic `2`, `(plotkinSum C₁ C₂).euclideanDual` is permutation equivalent to
`plotkinSum C₂.euclideanDual C₁.euclideanDual`. -/
theorem isPermutationEquivalent_euclideanDual_plotkinSum (C₁ C₂ : LinearCode F ι) :
    IsPermutationEquivalent (plotkinSum C₁ C₂).euclideanDual
      (plotkinSum C₂.euclideanDual C₁.euclideanDual) := by
  rw [euclideanDual_plotkinSum_eq_reindex_sumComm C₁ C₂]
  exact isPermutationEquivalent_reindex _ (Equiv.sumComm ι ι)

end CharTwo

end Duality

/-! ### Covering radius subadditivity for Plotkin sums -/

section CoveringRadius

variable {R A ι : Type*} [Ring R] [AddCommGroup A] [Module R A] [Fintype ι] [DecidableEq A]

/-- Pointwise sequential Plotkin decoding bound: for any word `y : ι ⊕ ι → A`, choosing a closest
codeword `u ∈ C₁` to the left block `y ∘ Sum.inl` bounds the distance from `y` to
`plotkinSum C₁ C₂` by `d_H(y ∘ Sum.inl, C₁) + d_H((y ∘ Sum.inr) - u, C₂)`. -/
theorem exists_mem_hammingDistInf_plotkinSum_le (C₁ C₂ : Submodule R (ι → A)) (y : ι ⊕ ι → A) :
    ∃ u ∈ C₁, hammingDist (fun i ↦ y (.inl i)) u =
        hammingDistInf (fun i ↦ y (.inl i)) (C₁ : Set (ι → A)) ∧
      hammingDistInf y (plotkinSum C₁ C₂ : Set (ι ⊕ ι → A)) ≤
        hammingDistInf (fun i ↦ y (.inl i)) (C₁ : Set (ι → A)) +
          hammingDistInf ((fun i ↦ y (.inr i)) - u) (C₂ : Set (ι → A)) := by
  let y₁ : ι → A := fun i ↦ y (.inl i)
  let y₂ : ι → A := fun i ↦ y (.inr i)
  obtain ⟨u, hu, hu_dist⟩ := exists_mem_hammingDist_eq_hammingDistInf y₁ ⟨0, C₁.zero_mem⟩
  obtain ⟨v, hv, hv_dist⟩ := exists_mem_hammingDist_eq_hammingDistInf (y₂ - u) ⟨0, C₂.zero_mem⟩
  refine ⟨u, hu, hu_dist, ?_⟩
  have hw_mem : Sum.elim u (u + v) ∈ (plotkinSum C₁ C₂ : Set (ι ⊕ ι → A)) :=
    sumElim_mem_plotkinSum hu hv
  have hy_eq : y = Sum.elim y₁ y₂ := (Sum.elim_comp_inl_inr y).symm
  have hshift : hammingDist y₂ (u + v) = hammingDist (y₂ - u) v := by
    rw [hammingDist_eq_hammingNorm_sub, hammingDist_eq_hammingNorm_sub]
    exact congrArg hammingNorm (sub_add_eq_sub_sub y₂ u v)
  calc
    hammingDistInf y (plotkinSum C₁ C₂ : Set (ι ⊕ ι → A))
        ≤ hammingDist y (Sum.elim u (u + v)) := hammingDistInf_le hw_mem
    _ = hammingDist (Sum.elim y₁ y₂) (Sum.elim u (u + v)) := by rw [← hy_eq]
    _ = hammingDist y₁ u + hammingDist y₂ (u + v) := hammingDist_sumElim y₁ u y₂ (u + v)
    _ = hammingDistInf y₁ (C₁ : Set (ι → A)) +
          hammingDistInf (y₂ - u) (C₂ : Set (ι → A)) := by rw [hu_dist, hshift, hv_dist]

/-- **Covering radius subadditivity for Plotkin sums**: over a finite alphabet,
`coveringRadius (plotkinSum C₁ C₂) ≤ coveringRadius C₁ + coveringRadius C₂`. -/
theorem coveringRadius_plotkinSum_le [Fintype A] (C₁ C₂ : Submodule R (ι → A)) :
    coveringRadius (plotkinSum C₁ C₂ : Set (ι ⊕ ι → A)) ≤
      coveringRadius (C₁ : Set (ι → A)) + coveringRadius (C₂ : Set (ι → A)) := by
  have hne : (plotkinSum C₁ C₂ : Set (ι ⊕ ι → A)).Nonempty := ⟨0, (plotkinSum C₁ C₂).zero_mem⟩
  have h₁_ne : (C₁ : Set (ι → A)).Nonempty := ⟨0, C₁.zero_mem⟩
  have h₂_ne : (C₂ : Set (ι → A)).Nonempty := ⟨0, C₂.zero_mem⟩
  rw [coveringRadius_le_iff hne]
  intro y
  obtain ⟨u, -, -, hdist_inf⟩ := exists_mem_hammingDistInf_plotkinSum_le C₁ C₂ y
  obtain ⟨w, hw, hw_dist⟩ := exists_mem_hammingDist_eq_hammingDistInf y hne
  refine ⟨w, hw, mem_hammingBall.mpr ?_⟩
  rw [hammingDist_comm w y, hw_dist]
  exact hdist_inf.trans (Nat.add_le_add (hammingDistInf_le_coveringRadius h₁_ne _)
    (hammingDistInf_le_coveringRadius h₂_ne _))

end CoveringRadius

/-! ### Non-degenerate `[4, 3, 2]_2` witness on `Fin 2 → ZMod 2` -/

section ConcreteWitness

/-- **Concrete Plotkin sum identification**: on `Fin 2 → ZMod 2`, the Plotkin sum of the ambient
space `⊤` and `repetitionCode (ZMod 2) (Fin 2)` equals the `[4, 3, 2]_2` single-parity-check code
`singleParityCheckCode (ZMod 2) (Fin 2 ⊕ Fin 2)`. -/
theorem top_plotkinSum_repetitionCode_fin_two_zmod_two :
    plotkinSum (⊤ : LinearCode (ZMod 2) (Fin 2)) (repetitionCode (ZMod 2) (Fin 2)) =
      singleParityCheckCode (ZMod 2) (Fin 2 ⊕ Fin 2) := by
  ext w
  rw [mem_plotkinSum_iff, mem_singleParityCheckCode, mem_repetitionCode]
  simp only [mem_top, true_and, Fintype.sum_sum_type, Fin.sum_univ_two]
  constructor
  · rintro ⟨a, ha⟩
    have h0 : w (.inr 0) - w (.inl 0) = a := (congrFun ha 0).symm
    have h1 : w (.inr 1) - w (.inl 1) = a := (congrFun ha 1).symm
    have hdec : ∀ x0 x1 y0 y1 : ZMod 2, y0 - x0 = y1 - x1 → x0 + x1 + (y0 + y1) = 0 := by decide
    exact hdec (w (.inl 0)) (w (.inl 1)) (w (.inr 0)) (w (.inr 1)) (h0.trans h1.symm)
  · intro hsum
    have hdec : ∀ x0 x1 y0 y1 : ZMod 2, x0 + x1 + (y0 + y1) = 0 → y0 - x0 = y1 - x1 := by decide
    refine ⟨w (.inr 0) - w (.inl 0), funext fun i ↦ ?_⟩
    fin_cases i
    · rfl
    · exact hdec (w (.inl 0)) (w (.inl 1)) (w (.inr 0)) (w (.inr 1)) hsum

/-- The binary Plotkin sum `plotkinSum ⊤ (repetitionCode (ZMod 2) (Fin 2))` has dimension `3`. -/
theorem finrank_top_plotkinSum_repetitionCode_fin_two_zmod_two :
    Module.finrank (ZMod 2)
      (plotkinSum (⊤ : LinearCode (ZMod 2) (Fin 2)) (repetitionCode (ZMod 2) (Fin 2))) = 3 := by
  have htop : Module.finrank (ZMod 2) (⊤ : LinearCode (ZMod 2) (Fin 2)) = 2 := by simp
  have hrep : Module.finrank (ZMod 2) (repetitionCode (ZMod 2) (Fin 2)) = 1 := by
    have hcard : Nat.card (repetitionCode (ZMod 2) (Fin 2)) = 2 ^ 1 := by
      rw [natCard_repetitionCode]; simp
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2)] at hcard
    exact Nat.pow_right_injective (by decide : 1 < 2) (by simpa using hcard)
  rw [Submodule.finrank_plotkinSum, htop, hrep]

/-- The binary Plotkin sum `plotkinSum ⊤ (repetitionCode (ZMod 2) (Fin 2))` has minimum Hamming
distance `2 = min (2 * 1) 2`. -/
theorem hammingMinDist_top_plotkinSum_repetitionCode_fin_two_zmod_two :
    ((plotkinSum (⊤ : LinearCode (ZMod 2) (Fin 2)) (repetitionCode (ZMod 2) (Fin 2)) :
      LinearCode (ZMod 2) (Fin 2 ⊕ Fin 2)) : Set (Fin 2 ⊕ Fin 2 → ZMod 2)).hammingMinDist = 2 := by
  have htop_ne : (⊤ : LinearCode (ZMod 2) (Fin 2)) ≠ ⊥ := top_ne_bot
  have hrep_ne : repetitionCode (ZMod 2) (Fin 2) ≠ ⊥ := by
    intro h
    have hmem : Function.const (Fin 2) (1 : ZMod 2) ∈ repetitionCode (ZMod 2) (Fin 2) :=
      (mem_repetitionCode _ _).mpr ⟨1, rfl⟩
    rw [h, mem_bot] at hmem
    exact one_ne_zero (congrFun hmem 0)
  have htop_dist :
      ((⊤ : LinearCode (ZMod 2) (Fin 2)) : Set (Fin 2 → ZMod 2)).hammingMinDist = 1 := by
    have h1_mem : (Pi.single 0 1 : Fin 2 → ZMod 2) ∈ (⊤ : LinearCode (ZMod 2) (Fin 2)) := mem_top
    have h1_ne : (Pi.single 0 1 : Fin 2 → ZMod 2) ≠ 0 := by simp
    have hle := Set.hammingMinDist_le_hammingNorm
      (⊤ : LinearCode (ZMod 2) (Fin 2)).zero_mem h1_mem h1_ne
    have hwt : hammingNorm (Pi.single 0 1 : Fin 2 → ZMod 2) = 1 := by decide
    have hpos : 0 < ((⊤ : LinearCode (ZMod 2) (Fin 2)) : Set (Fin 2 → ZMod 2)).hammingMinDist :=
      Set.hammingMinDist_pos_iff.mpr ⟨0, mem_top, Pi.single 0 1, h1_mem, h1_ne.symm⟩
    omega
  rw [hammingMinDist_plotkinSum htop_ne hrep_ne, htop_dist, hammingMinDist_repetitionCode]
  simp

/-- The binary Plotkin sum `plotkinSum ⊤ (repetitionCode (ZMod 2) (Fin 2))` has exact covering
radius `1`. -/
theorem coveringRadius_top_plotkinSum_repetitionCode_fin_two_zmod_two :
    coveringRadius
      ((plotkinSum (⊤ : LinearCode (ZMod 2) (Fin 2)) (repetitionCode (ZMod 2) (Fin 2)) :
        LinearCode (ZMod 2) (Fin 2 ⊕ Fin 2)) : Set (Fin 2 ⊕ Fin 2 → ZMod 2)) = 1 := by
  let P : LinearCode (ZMod 2) (Fin 2 ⊕ Fin 2) :=
    plotkinSum (⊤ : LinearCode (ZMod 2) (Fin 2)) (repetitionCode (ZMod 2) (Fin 2))
  apply le_antisymm
  · have hle := LinearCode.coveringRadius_le_card_sub_finrank P
    rw [finrank_top_plotkinSum_repetitionCode_fin_two_zmod_two] at hle
    simpa using hle
  · have hne : (P : Set (Fin 2 ⊕ Fin 2 → ZMod 2)).Nonempty := ⟨0, P.zero_mem⟩
    let e₀ : Fin 2 ⊕ Fin 2 → ZMod 2 := Pi.single (.inl 0) 1
    have he₀_notMem : e₀ ∉ P := by
      rw [show P = singleParityCheckCode (ZMod 2) (Fin 2 ⊕ Fin 2) from
        top_plotkinSum_repetitionCode_fin_two_zmod_two, mem_singleParityCheckCode]
      decide
    obtain ⟨c, hc, hdist⟩ := exists_mem_hammingDist_eq_hammingDistInf e₀ hne
    have hne_c : e₀ ≠ c := fun h ↦ he₀_notMem (h ▸ hc)
    have hpos : 1 ≤ hammingDistInf e₀ (P : Set (Fin 2 ⊕ Fin 2 → ZMod 2)) := by
      rw [← hdist]
      exact hammingDist_pos.mpr hne_c
    exact hpos.trans (hammingDistInf_le_coveringRadius hne e₀)

/-- The `[4, 3, 2]_2` Plotkin sum `plotkinSum ⊤ (repetitionCode (ZMod 2) (Fin 2))` attains the
subadditivity bound `coveringRadius_plotkinSum_le` with exact equality `1 = 0 + 1`. -/
theorem coveringRadius_top_plotkinSum_repetitionCode_fin_two_zmod_two_eq_add :
    coveringRadius
      ((plotkinSum (⊤ : LinearCode (ZMod 2) (Fin 2)) (repetitionCode (ZMod 2) (Fin 2)) :
        LinearCode (ZMod 2) (Fin 2 ⊕ Fin 2)) : Set (Fin 2 ⊕ Fin 2 → ZMod 2)) =
      coveringRadius ((⊤ : LinearCode (ZMod 2) (Fin 2)) : Set (Fin 2 → ZMod 2)) +
        coveringRadius (repetitionCode (ZMod 2) (Fin 2) : Set (Fin 2 → ZMod 2)) := by
  have htop : coveringRadius ((⊤ : LinearCode (ZMod 2) (Fin 2)) : Set (Fin 2 → ZMod 2)) = 0 := by
    refine Nat.eq_zero_of_le_zero ((coveringRadius_le_iff ⟨0, mem_top⟩).mpr fun y ↦ ?_)
    exact ⟨y, mem_top, self_mem_hammingBall y 0⟩
  have hrep : coveringRadius (repetitionCode (ZMod 2) (Fin 2) : Set (Fin 2 → ZMod 2)) = 1 := by
    apply le_antisymm
    · have hcard : Nat.card (repetitionCode (ZMod 2) (Fin 2)) = 2 ^ 1 := by
        rw [natCard_repetitionCode]; simp
      rw [Module.natCard_eq_pow_finrank (K := ZMod 2)] at hcard
      have hdim : Module.finrank (ZMod 2) (repetitionCode (ZMod 2) (Fin 2)) = 1 :=
        Nat.pow_right_injective (by decide : 1 < 2) (by simpa using hcard)
      have hle := LinearCode.coveringRadius_le_card_sub_finrank (repetitionCode (ZMod 2) (Fin 2))
      simpa [hdim] using hle
    · have hne : (repetitionCode (ZMod 2) (Fin 2) : Set (Fin 2 → ZMod 2)).Nonempty :=
        ⟨0, (repetitionCode (ZMod 2) (Fin 2)).zero_mem⟩
      let e₀ : Fin 2 → ZMod 2 := Pi.single 0 1
      have he₀_notMem : e₀ ∉ repetitionCode (ZMod 2) (Fin 2) := by
        rw [mem_repetitionCode]
        rintro ⟨a, ha⟩
        have h0 : a = 1 := by simpa [e₀] using congrFun ha 0
        have h1 : a = 0 := by simpa [e₀] using congrFun ha 1
        exact one_ne_zero (h0.symm.trans h1)
      obtain ⟨c, hc, hdist⟩ := exists_mem_hammingDist_eq_hammingDistInf e₀ hne
      have hpos : 1 ≤ hammingDistInf e₀ (repetitionCode (ZMod 2) (Fin 2) : Set (Fin 2 → ZMod 2)) :=
        hdist ▸ hammingDist_pos.mpr fun h ↦ he₀_notMem (h ▸ hc)
      exact hpos.trans (hammingDistInf_le_coveringRadius hne e₀)
  rw [coveringRadius_top_plotkinSum_repetitionCode_fin_two_zmod_two, htop, hrep, zero_add]

end ConcreteWitness

end CodingTheory

namespace ReedMuller

open Finset PaperLib.Submodule TauCeti
open scoped BigOperators

/-! ### Lexicographic binary coordinate indexing and Plotkin split -/

section BinaryIndexing

/-- Equivalence splitting `Fin (2 ^ m) ⊕ Fin (2 ^ m)` into `Fin (2 ^ (m + 1))` by placing the
first block at `0, ..., 2 ^ m - 1` and the second block at `2 ^ m, ..., 2 ^ (m + 1) - 1`. -/
def splitFinTwoPowEquiv (m : ℕ) : Fin (2 ^ m) ⊕ Fin (2 ^ m) ≃ Fin (2 ^ (m + 1)) where
  toFun
    | .inl k => ⟨k.val, lt_of_lt_of_le k.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_succ m))⟩
    | .inr k => ⟨2 ^ m + k.val, by rw [pow_succ, mul_two]; omega⟩
  invFun k :=
    if hk : k.val < 2 ^ m then .inl ⟨k.val, hk⟩
    else .inr ⟨k.val - 2 ^ m, by rw [pow_succ, mul_two] at *; omega⟩
  left_inv z := by
    cases z with
    | inl k => simp [k.isLt]
    | inr k =>
      have hnot : ¬ (2 ^ m + k.val < 2 ^ m) := by omega
      simp [hnot]
  right_inv k := by
    by_cases hk : k.val < 2 ^ m
    · simp [hk]
    · simp [hk, Nat.add_sub_cancel' (le_of_not_gt hk)]

/-- Left injection evaluation of `splitFinTwoPowEquiv m`. -/
@[simp]
theorem splitFinTwoPowEquiv_apply_inl (m : ℕ) (k : Fin (2 ^ m)) :
    splitFinTwoPowEquiv m (.inl k) =
      ⟨k.val, lt_of_lt_of_le k.isLt (Nat.pow_le_pow_right (by omega) (Nat.le_succ m))⟩ :=
  (rfl)

/-- Right injection evaluation of `splitFinTwoPowEquiv m`. -/
@[simp]
theorem splitFinTwoPowEquiv_apply_inr (m : ℕ) (k : Fin (2 ^ m)) :
    splitFinTwoPowEquiv m (.inr k) =
      ⟨2 ^ m + k.val, by rw [pow_succ, mul_two]; omega⟩ :=
  (rfl)

/-- Equivalence splitting `(Fin m → ZMod 2) ⊕ (Fin m → ZMod 2)` into `Fin (m + 1) → ZMod 2`
by prepending leading bit `0` on `.inl` and leading bit `1` on `.inr`. -/
def funSplitEquiv (m : ℕ) : (Fin m → ZMod 2) ⊕ (Fin m → ZMod 2) ≃ (Fin (m + 1) → ZMod 2) where
  toFun
    | .inl x => Fin.cons 0 x
    | .inr x => Fin.cons 1 x
  invFun y := if y 0 = 0 then .inl (Fin.tail y) else .inr (Fin.tail y)
  left_inv z := by
    cases z with
    | inl x => simp
    | inr x => simp
  right_inv y := by
    by_cases hy0 : y 0 = 0
    · simp only [hy0, ↓reduceIte]
      conv_rhs => rw [← Fin.cons_self_tail y, hy0]
    · have hy1 : y 0 = 1 := by
        have hy0_eq := hy0
        generalize y 0 = b at hy0_eq ⊢
        fin_cases b
        · exact absurd rfl hy0_eq
        · rfl
      simp only [hy0, ↓reduceIte]
      conv_rhs => rw [← Fin.cons_self_tail y, hy1]

/-- Left injection evaluation of `funSplitEquiv m`. -/
@[simp]
theorem funSplitEquiv_apply_inl (m : ℕ) (x : Fin m → ZMod 2) :
    funSplitEquiv m (.inl x) = Fin.cons 0 x :=
  (rfl)

/-- Right injection evaluation of `funSplitEquiv m`. -/
@[simp]
theorem funSplitEquiv_apply_inr (m : ℕ) (x : Fin m → ZMod 2) :
    funSplitEquiv m (.inr x) = Fin.cons 1 x :=
  (rfl)

/-- Inverse evaluation of `funSplitEquiv m` on `Fin.cons 0 x`. -/
@[simp]
theorem funSplitEquiv_symm_cons_zero (m : ℕ) (x : Fin m → ZMod 2) :
    (funSplitEquiv m).symm (Fin.cons 0 x) = .inl x :=
  (funSplitEquiv m).symm_apply_apply (.inl x)

/-- Inverse evaluation of `funSplitEquiv m` on `Fin.cons 1 x`. -/
@[simp]
theorem funSplitEquiv_symm_cons_one (m : ℕ) (x : Fin m → ZMod 2) :
    (funSplitEquiv m).symm (Fin.cons 1 x) = .inr x :=
  (funSplitEquiv m).symm_apply_apply (.inr x)

/-- Upper bound `∑ j : Fin m, (x j).val * 2 ^ (m - 1 - j.val) < 2 ^ m` for the binary evaluation
of any bit vector `x : Fin m → ZMod 2`. -/
theorem sum_val_mul_two_pow_lt {m : ℕ} (x : Fin m → ZMod 2) :
    ∑ j : Fin m, (x j).val * 2 ^ (m - 1 - j.val) < 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have h0 : (x 0).val ≤ 1 := by
      have hlt : (x 0).val < 2 := ZMod.val_lt (x 0)
      omega
    have hexp (i : Fin m) : (m + 1) - 1 - (i.succ : ℕ) = m - 1 - i.val := by
      simp only [Fin.val_succ]
      omega
    have htail : ∑ i : Fin m, (x i.succ).val * 2 ^ ((m + 1) - 1 - (i.succ : ℕ)) < 2 ^ m := by
      simp_rw [hexp]
      exact ih (Fin.tail x)
    have hpow : (m + 1) - 1 - (0 : Fin (m + 1)).val = m := by simp
    rw [hpow, pow_succ, mul_two]
    nlinarith [Nat.pow_pos (a := 2) (n := m) (by omega)]

private def binaryExpand (m : ℕ) (k : Fin (2 ^ m)) : Fin m → ZMod 2 :=
  fun j ↦ ((k.val / 2 ^ (m - 1 - j.val) : ℕ) : ZMod 2)

private def binaryEval (m : ℕ) (x : Fin m → ZMod 2) : Fin (2 ^ m) :=
  ⟨∑ j : Fin m, (x j).val * 2 ^ (m - 1 - j.val), sum_val_mul_two_pow_lt x⟩

private lemma binaryExpand_split_inl (m : ℕ) (k : Fin (2 ^ m)) :
    binaryExpand (m + 1) (splitFinTwoPowEquiv m (.inl k)) = Fin.cons 0 (binaryExpand m k) := by
  ext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp [binaryExpand, Nat.div_eq_of_lt k.isLt]
  · simp only [binaryExpand, splitFinTwoPowEquiv_apply_inl, Fin.val_succ, Fin.cons_succ]
    have hexp : (m + 1) - 1 - (i.val + 1) = m - 1 - i.val := by omega
    rw [hexp]

private lemma binaryExpand_split_inr (m : ℕ) (k : Fin (2 ^ m)) :
    binaryExpand (m + 1) (splitFinTwoPowEquiv m (.inr k)) = Fin.cons 1 (binaryExpand m k) := by
  ext j
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp only [binaryExpand, splitFinTwoPowEquiv_apply_inr, Fin.val_zero, tsub_zero,
      add_tsub_cancel_right, Fin.cons_zero]
    have hdiv : (2 ^ m + k.val) / 2 ^ m = 1 := by
      rw [Nat.add_div_of_dvd_right (dvd_refl _), Nat.div_self (by positivity),
        Nat.div_eq_of_lt k.isLt, add_zero]
    rw [hdiv, Nat.cast_one]
  · simp only [binaryExpand, splitFinTwoPowEquiv_apply_inr, Fin.val_succ, Fin.cons_succ]
    set d := m - 1 - i.val
    have hexp : (m + 1) - 1 - (i.val + 1) = d := by omega
    rw [hexp]
    have hdvd : 2 ^ d ∣ 2 ^ m := Nat.pow_dvd_pow 2 (by omega)
    have hdiv_pow : 2 ^ m / 2 ^ d = 2 * 2 ^ (m - d - 1) := by
      rw [Nat.pow_div (by omega) (by omega), ← pow_succ']
      congr 1
      omega
    rw [Nat.add_div_of_dvd_right hdvd, hdiv_pow, Nat.cast_add, Nat.cast_mul,
      show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul, zero_add]

private lemma binaryEval_cons_zero (m : ℕ) (x : Fin m → ZMod 2) :
    binaryEval (m + 1) (Fin.cons 0 x) = splitFinTwoPowEquiv m (.inl (binaryEval m x)) := by
  ext
  simp only [binaryEval, Fin.sum_univ_succ, Fin.val_zero, Fin.cons_zero, ZMod.val_zero, zero_mul,
    zero_add, Fin.val_succ, Fin.cons_succ, add_tsub_cancel_right, splitFinTwoPowEquiv_apply_inl]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp : m - (i.val + 1) = m - 1 - i.val := by omega
  rw [hexp]

private lemma binaryEval_cons_one (m : ℕ) (x : Fin m → ZMod 2) :
    binaryEval (m + 1) (Fin.cons 1 x) = splitFinTwoPowEquiv m (.inr (binaryEval m x)) := by
  ext
  simp only [binaryEval, Fin.sum_univ_succ, Fin.val_zero, tsub_zero, add_tsub_cancel_right,
    Fin.cons_zero, ZMod.val_one, one_mul, Fin.val_succ, Fin.cons_succ,
    splitFinTwoPowEquiv_apply_inr]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp : m - (i.val + 1) = m - 1 - i.val := by omega
  rw [hexp]

private lemma binaryEval_binaryExpand (m : ℕ) (k : Fin (2 ^ m)) :
    binaryEval m (binaryExpand m k) = k := by
  induction m with
  | zero =>
    ext
    omega
  | succ m ih =>
    obtain ⟨z, rfl⟩ := (splitFinTwoPowEquiv m).surjective k
    cases z with
    | inl k₀ => rw [binaryExpand_split_inl, binaryEval_cons_zero, ih]
    | inr k₀ => rw [binaryExpand_split_inr, binaryEval_cons_one, ih]

private lemma binaryExpand_binaryEval (m : ℕ) (x : Fin m → ZMod 2) :
    binaryExpand m (binaryEval m x) = x := by
  induction m with
  | zero =>
    ext j
    exact j.elim0
  | succ m ih =>
    obtain ⟨z, rfl⟩ := (funSplitEquiv m).surjective x
    cases z with
    | inl x₀ => rw [funSplitEquiv_apply_inl, binaryEval_cons_zero, binaryExpand_split_inl, ih]
    | inr x₀ => rw [funSplitEquiv_apply_inr, binaryEval_cons_one, binaryExpand_split_inr, ih]

/-- Lexicographic (MSB-first) binary coordinate indexing equivalence
`Fin (2 ^ m) ≃ (Fin m → ZMod 2)`, mapping `k` to `j ↦ ((k.val / 2 ^ (m - 1 - j.val)) : ZMod 2)`
so that `0, 1, ..., 2 ^ m - 1` corresponds to `((0,...,0), (0,...,1), ..., (1,...,1))`. -/
def finTwoPowEquivFun (m : ℕ) : Fin (2 ^ m) ≃ (Fin m → ZMod 2) where
  toFun := binaryExpand m
  invFun := binaryEval m
  left_inv := binaryEval_binaryExpand m
  right_inv := binaryExpand_binaryEval m

/-- Pointwise coordinate evaluation of `finTwoPowEquivFun m`. -/
@[simp, grind =]
theorem finTwoPowEquivFun_apply (m : ℕ) (k : Fin (2 ^ m)) (j : Fin m) :
    finTwoPowEquivFun m k j = ((k.val / 2 ^ (m - 1 - j.val) : ℕ) : ZMod 2) :=
  (rfl)

/-- Inverse evaluation of `finTwoPowEquivFun m`. -/
@[simp]
theorem finTwoPowEquivFun_symm_apply (m : ℕ) (x : Fin m → ZMod 2) :
    (finTwoPowEquivFun m).symm x =
      ⟨∑ j : Fin m, (x j).val * 2 ^ (m - 1 - j.val), sum_val_mul_two_pow_lt x⟩ :=
  (rfl)

/-- Compatibility of the lexicographic binary expansion `finTwoPowEquivFun` with the block split
`splitFinTwoPowEquiv` on `Fin (2 ^ (m + 1))` and `funSplitEquiv` on `Fin (m + 1) → ZMod 2`. -/
theorem finTwoPowEquivFun_splitFinTwoPowEquiv (m : ℕ)
    (z : Fin (2 ^ m) ⊕ Fin (2 ^ m)) :
    finTwoPowEquivFun (m + 1) (splitFinTwoPowEquiv m z) =
      funSplitEquiv m (Sum.map (finTwoPowEquivFun m) (finTwoPowEquivFun m) z) := by
  cases z with
  | inl k => exact binaryExpand_split_inl m k
  | inr k => exact binaryExpand_split_inr m k

end BinaryIndexing

/-! ### Binary Reed–Muller parameters and Plotkin decomposition -/

section BinaryReedMuller

/-- Exact dimension of the $r$-th order binary Reed–Muller code $\mathcal{R}_2(r, m)$ for
$r, m \in \mathbb{N}$: $\dim_{\mathbb{F}_2} \mathcal{R}_2(r, m) = \sum_{i = 0}^r \binom{m}{i}$. -/
theorem finrank_reedMullerCode_binary (r m : ℕ) :
    Module.finrank (ZMod 2) (reedMullerCode (ZMod 2) (r : ℤ) m) =
      ∑ i ∈ Finset.range (r + 1), Nat.choose m i := by
  rw [finrank_reedMullerCode, ZMod.card]
  let S : Finset (Finset (Fin m)) :=
    (Finset.univ : Finset (Finset (Fin m))).filter fun s ↦ s.card ≤ r
  have hbij :
      ((reducedExponents 2 m).filter fun i ↦ (∑ j, i j : ℤ) ≤ (r : ℤ)).card = S.card := by
    refine Finset.card_bij (fun i _ ↦ Finset.univ.filter fun j ↦ i j = 1)
      (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_) (fun s hs ↦ ?_)
    · rcases Finset.mem_filter.mp hi with ⟨hi_red, hi_sum⟩
      have hilt := mem_reducedExponents_iff.mp hi_red
      rw [← Nat.cast_sum, Int.ofNat_le] at hi_sum
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hcard_le : (Finset.univ.filter fun j ↦ i j = 1).card ≤ ∑ j : Fin m, i j := by
        rw [Finset.card_filter]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        split_ifs with hj <;> omega
      exact hcard_le.trans hi_sum
    · rcases Finset.mem_filter.mp hi₁ with ⟨hi₁_red, _⟩
      rcases Finset.mem_filter.mp hi₂ with ⟨hi₂_red, _⟩
      have hlt₁ := mem_reducedExponents_iff.mp hi₁_red
      have hlt₂ := mem_reducedExponents_iff.mp hi₂_red
      ext j
      have hj_iff : i₁ j = 1 ↔ i₂ j = 1 := by
        simpa using Finset.ext_iff.mp heq j
      have h1 := hlt₁ j
      have h2 := hlt₂ j
      omega
    · rcases Finset.mem_filter.mp hs with ⟨_, hs_le⟩
      let i : Fin m → ℕ := fun j ↦ if j ∈ s then 1 else 0
      refine ⟨i, Finset.mem_filter.mpr ⟨mem_reducedExponents_iff.mpr fun j ↦ ?_, ?_⟩, ?_⟩
      · dsimp only [i]
        split_ifs <;> omega
      · rw [← Nat.cast_sum, Int.ofNat_le]
        have hsum_eq : ∑ j : Fin m, i j = s.card := by
          simp [i]
        rw [hsum_eq]
        exact hs_le
      · ext j
        simp [i]
  have hS_eq : S = (Finset.range (r + 1)).biUnion
      (fun k ↦ (Finset.univ : Finset (Fin m)).powersetCard k) := by
    ext s
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ]
    exact ⟨fun h ↦ ⟨s.card, Nat.lt_succ_of_le h, rfl⟩,
      fun ⟨_, hk, hcard⟩ ↦ hcard ▸ Nat.lt_succ_iff.mp hk⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (r + 1) : Set ℕ)
      (fun k ↦ (Finset.univ : Finset (Fin m)).powersetCard k) := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro s hs₁ hs₂
    rw [Finset.mem_powersetCard] at hs₁ hs₂
    exact hne (hs₁.2.symm.trans hs₂.2)
  rw [hbij, hS_eq, Finset.card_biUnion hdisj]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma tail_mem_reedMullerCode_of_mem (F : Type*) [Field F] [Fintype F]
    (r : ℤ) (m : ℕ) {u : (Fin m → F) → F} (hu : u ∈ reedMullerCode F r m) :
    (fun y : Fin (m + 1) → F ↦ u (Fin.tail y)) ∈ reedMullerCode F r (m + 1) := by
  rw [reedMullerCode_def] at hu
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨i, hi, rfl⟩
    rcases mem_reducedExponentsLE_iff.mp hi with ⟨hilt, hisum⟩
    let c : Fin (m + 1) → ℕ := Fin.cons 0 i
    have hcons_red : c ∈ reducedExponents (Fintype.card F) (m + 1) :=
      mem_reducedExponents_iff.mpr (Fin.cases Fintype.card_pos hilt)
    have hcons_sum : (∑ j : Fin (m + 1), (c j : ℤ)) ≤ r := by
      simpa [c, Fin.sum_univ_succ] using hisum
    have hfun : (fun y : Fin (m + 1) → F ↦ monomialFun F i (Fin.tail y)) =
        monomialFun F c := by
      ext y
      simp [c, monomialFun_apply, Fin.prod_univ_succ, Fin.tail]
    rw [hfun]
    exact monomialFun_mem_reedMullerCode F hcons_red hcons_sum
  · exact Submodule.zero_mem _
  · intro f g _ _ hf hg
    exact Submodule.add_mem _ hf hg
  · intro c f _ hf
    exact Submodule.smul_mem _ c hf

private lemma coordZero_mul_tail_mem_reedMullerCode_of_mem (F : Type*) [Field F] [Fintype F]
    (r : ℤ) (m : ℕ) {v : (Fin m → F) → F} (hv : v ∈ reedMullerCode F (r - 1) m) :
    (fun y : Fin (m + 1) → F ↦ y 0 * v (Fin.tail y)) ∈ reedMullerCode F r (m + 1) := by
  rw [reedMullerCode_def] at hv
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨i, hi, rfl⟩
    rcases mem_reducedExponentsLE_iff.mp hi with ⟨hilt, hisum⟩
    let c : Fin (m + 1) → ℕ := Fin.cons 1 i
    have hcons_red : c ∈ reducedExponents (Fintype.card F) (m + 1) :=
      mem_reducedExponents_iff.mpr (Fin.cases Fintype.one_lt_card hilt)
    have hcons_sum : (∑ j : Fin (m + 1), (c j : ℤ)) ≤ r := by
      simp only [c, Fin.sum_univ_succ, Fin.cons_zero, Nat.cast_one, Fin.cons_succ]
      omega
    have hfun : (fun y : Fin (m + 1) → F ↦ y 0 * monomialFun F i (Fin.tail y)) =
        monomialFun F c := by
      ext y
      simp [c, monomialFun_apply, Fin.prod_univ_succ, Fin.tail]
    rw [hfun]
    exact monomialFun_mem_reedMullerCode F hcons_red hcons_sum
  · simp only [Pi.zero_apply, mul_zero]
    exact (reedMullerCode F r (m + 1)).zero_mem
  · intro f g _ _ hf hg
    have hadd : (fun y : Fin (m + 1) → F ↦ y 0 * (f + g) (Fin.tail y)) =
        (fun y ↦ y 0 * f (Fin.tail y)) + (fun y ↦ y 0 * g (Fin.tail y)) := by
      ext y
      simp [mul_add]
    rw [hadd]
    exact Submodule.add_mem _ hf hg
  · intro c f _ hf
    have hsmul : (fun y : Fin (m + 1) → F ↦ y 0 * (c • f) (Fin.tail y)) =
        c • (fun y ↦ y 0 * f (Fin.tail y)) := by
      ext y
      simp [mul_left_comm]
    rw [hsmul]
    exact Submodule.smul_mem _ c hf

/-- **Plotkin decomposition of binary Reed–Muller codes**: reindexing
`reedMullerCode (ZMod 2) r (m + 1)` along `funSplitEquiv m` yields
`plotkinSum (reedMullerCode (ZMod 2) r m) (reedMullerCode (ZMod 2) (r - 1) m)`. -/
theorem reedMullerCode_binary_eq_plotkinSum (r : ℤ) (m : ℕ) :
    reindex (reedMullerCode (ZMod 2) r (m + 1)) (funSplitEquiv m) =
      plotkinSum (reedMullerCode (ZMod 2) r m) (reedMullerCode (ZMod 2) (r - 1) m) := by
  apply le_antisymm
  · rw [reindex_def, reedMullerCode_def, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, hi, rfl⟩, rfl⟩
    rcases mem_reducedExponentsLE_iff.mp hi with ⟨hilt, hisum⟩
    rw [ZMod.card] at hilt
    have hi0 : i 0 < 2 := hilt 0
    have hitail_red : Fin.tail i ∈ reducedExponents (Fintype.card (ZMod 2)) m := by
      rw [ZMod.card, mem_reducedExponents_iff]
      intro j
      exact hilt j.succ
    have hisum_split : (i 0 : ℤ) + (∑ j : Fin m, (Fin.tail i j : ℤ)) ≤ r := by
      simpa [Fin.sum_univ_succ, Fin.tail] using hisum
    have hcons (b : ZMod 2) (x : Fin m → ZMod 2) :
        monomialFun (ZMod 2) i (Fin.cons b x) =
          b ^ i 0 * monomialFun (ZMod 2) (Fin.tail i) x := by
      rw [monomialFun_apply, monomialFun_apply, Fin.prod_univ_succ]
      simp [Fin.tail]
    rw [SetLike.mem_coe, mem_plotkinSum_iff]
    interval_cases h0 : i 0
    · have hleft : (fun x : Fin m → ZMod 2 ↦
          (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (funSplitEquiv m)).toLinearMap
            (monomialFun (ZMod 2) i) (.inl x)) = monomialFun (ZMod 2) (Fin.tail i) := by
        ext x
        change monomialFun (ZMod 2) i (funSplitEquiv m (.inl x)) =
          monomialFun (ZMod 2) (Fin.tail i) x
        rw [funSplitEquiv_apply_inl, hcons, pow_zero, one_mul]
      have hright : (fun x : Fin m → ZMod 2 ↦
          (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (funSplitEquiv m)).toLinearMap
            (monomialFun (ZMod 2) i) (.inr x) -
          (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (funSplitEquiv m)).toLinearMap
            (monomialFun (ZMod 2) i) (.inl x)) = 0 := by
        ext x
        change monomialFun (ZMod 2) i (funSplitEquiv m (.inr x)) -
          monomialFun (ZMod 2) i (funSplitEquiv m (.inl x)) = 0
        rw [funSplitEquiv_apply_inr, funSplitEquiv_apply_inl, hcons, hcons, pow_zero, pow_zero,
          sub_self]
      rw [hleft, hright]
      exact ⟨monomialFun_mem_reedMullerCode (ZMod 2) hitail_red (by omega), Submodule.zero_mem _⟩
    · have hleft : (fun x : Fin m → ZMod 2 ↦
          (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (funSplitEquiv m)).toLinearMap
            (monomialFun (ZMod 2) i) (.inl x)) = 0 := by
        ext x
        change monomialFun (ZMod 2) i (funSplitEquiv m (.inl x)) = 0
        rw [funSplitEquiv_apply_inl, hcons, pow_one, zero_mul]
      have hright : (fun x : Fin m → ZMod 2 ↦
          (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (funSplitEquiv m)).toLinearMap
            (monomialFun (ZMod 2) i) (.inr x) -
          (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (funSplitEquiv m)).toLinearMap
            (monomialFun (ZMod 2) i) (.inl x)) = monomialFun (ZMod 2) (Fin.tail i) := by
        ext x
        change monomialFun (ZMod 2) i (funSplitEquiv m (.inr x)) -
          monomialFun (ZMod 2) i (funSplitEquiv m (.inl x)) =
          monomialFun (ZMod 2) (Fin.tail i) x
        rw [funSplitEquiv_apply_inr, funSplitEquiv_apply_inl, hcons, hcons, pow_one, pow_one,
          one_mul, zero_mul, sub_zero]
      rw [hleft, hright]
      exact ⟨Submodule.zero_mem _, monomialFun_mem_reedMullerCode (ZMod 2) hitail_red (by omega)⟩
  · intro w hw
    rw [mem_plotkinSum_iff] at hw
    rcases hw with ⟨hu, hv⟩
    let u : (Fin m → ZMod 2) → ZMod 2 := fun x ↦ w (.inl x)
    let v : (Fin m → ZMod 2) → ZMod 2 := fun x ↦ w (.inr x) - w (.inl x)
    let f : (Fin (m + 1) → ZMod 2) → ZMod 2 := fun y ↦ u (Fin.tail y) + y 0 * v (Fin.tail y)
    have hf : f ∈ reedMullerCode (ZMod 2) r (m + 1) :=
      Submodule.add_mem _ (tail_mem_reedMullerCode_of_mem (ZMod 2) r m hu)
        (coordZero_mul_tail_mem_reedMullerCode_of_mem (ZMod 2) r m hv)
    rw [mem_reindex]
    refine ⟨f, hf, fun z ↦ ?_⟩
    cases z with
    | inl x => simp [f, u]
    | inr x => simp [f, u, v]

/-- Exact minimum Hamming distance of the binary Reed–Muller code $\mathcal{R}_2(r, m)$ for
$0 \le r \le m$: $d(\mathcal{R}_2(r, m)) = 2^{m - r}$. -/
theorem hammingMinDist_reedMullerCode_binary {r m : ℕ} (hr : r ≤ m) :
    (reedMullerCode (ZMod 2) (r : ℤ) m : Set ((Fin m → ZMod 2) → ZMod 2)).hammingMinDist =
      2 ^ (m - r) :=
  hammingMinDist_reedMullerCode_zmod_two hr

/-- Euclidean dual of a binary Reed–Muller code: for $r < m$,
$\mathcal{R}_2(r, m)^\perp = \mathcal{R}_2(m - r - 1, m)$. -/
theorem euclideanDual_reedMullerCode_binary {r m : ℕ} (hr : r < m) :
    (reedMullerCode (ZMod 2) (r : ℤ) m).euclideanDual =
      reedMullerCode (ZMod 2) ((m - r - 1 : ℕ) : ℤ) m := by
  rw [euclideanDual_reedMullerCode, ZMod.card]
  congr 2
  omega

end BinaryReedMuller

/-! ### Concrete Plotkin and binary Reed–Muller witnesses -/

section Witnesses

/-- Plotkin decomposition witness for $\mathcal{R}_2(1, 2)$: reindexing
`reedMullerCode (ZMod 2) 1 2` along `funSplitEquiv 1` yields
`plotkinSum (reedMullerCode (ZMod 2) 1 1) (reedMullerCode (ZMod 2) 0 1)`. -/
theorem plotkinSum_reedMullerCode_one_two :
    reindex (reedMullerCode (ZMod 2) 1 2) (funSplitEquiv 1) =
      plotkinSum (reedMullerCode (ZMod 2) 1 1) (reedMullerCode (ZMod 2) 0 1) := by
  simpa using reedMullerCode_binary_eq_plotkinSum 1 1

/-- Dimension and minimum Hamming distance witness for $\mathcal{R}_2(1, 2)$:
$\dim_{\mathbb{F}_2} \mathcal{R}_2(1, 2) = 3$ and $d_{\mathrm{H}}(\mathcal{R}_2(1, 2)) = 2$. -/
theorem finrank_and_hammingMinDist_reedMullerCode_one_two :
    Module.finrank (ZMod 2) (reedMullerCode (ZMod 2) (1 : ℕ) 2) = 3 ∧
      (reedMullerCode (ZMod 2) (1 : ℕ) 2 : Set ((Fin 2 → ZMod 2) → ZMod 2)).hammingMinDist =
        2 := by
  refine ⟨?_, ?_⟩
  · rw [finrank_reedMullerCode_binary]
    decide
  · rw [hammingMinDist_reedMullerCode_binary (by omega)]
    norm_num

end Witnesses

end ReedMuller

end PaperLib
