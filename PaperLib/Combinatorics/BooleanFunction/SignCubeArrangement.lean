module

public import PaperLib.Combinatorics.BooleanFunction.LinearThreshold
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Subspace Sign-Cube Bounds and Central Hyperplane Arrangements

Establishes the coordinate-projection bound $|U \cap \{-1, +1\}^\iota| \le 2^{\dim U}$,
positive sign half-cube spanning properties, dot-product orthogonal complements, and the
inductive central hyperplane flat-to-region inequality bounding the number of $\pm 1$-spanned
subspaces by the number of self-dual linear threshold Boolean functions.

## Main declarations

- `BooleanFunction.coordRestrict`, `BooleanFunction.exists_finset_bijective_coordRestrict`,
  `BooleanFunction.card_signCube_mem_submodule_le`.
- `BooleanFunction.posSignHalfCube`, `BooleanFunction.card_posSignHalfCube`,
  `BooleanFunction.two_mul_card_posSignHalfCube_mem_submodule`,
  `BooleanFunction.two_mul_card_posSignHalfCube_mem_submodule_le`,
  `BooleanFunction.submodule_eq_span_posSignHalfCube`.
- `BooleanFunction.dotOrtho`, `BooleanFunction.dotOrtho_dotOrtho`,
  `BooleanFunction.hyperplaneFlats`, `BooleanFunction.hyperplaneRegions`,
  `BooleanFunction.card_hyperplaneFlats_le_card_hyperplaneRegions`,
  `BooleanFunction.card_hyperplaneRegions_posSignHalfCube`,
  `BooleanFunction.card_subspaces_spanned_by_posSignHalfCube_le`.

## References

* Anna A. Taranenko, *Multidimensional threshold matrices and extremal matrices of order $2$*,
  arXiv:2210.12405 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace BooleanFunction

/-! ### Coordinate-Projection Sign-Cube Bound -/

section SubspaceSignCube

/-- Coordinate restriction linear map from a subspace $U \le \mathbb{R}^\iota$ to $\mathbb{R}^J$. -/
def coordRestrict {ι : Type*} (U : Submodule ℝ (ι → ℝ)) (J : Finset ι) : U →ₗ[ℝ] (J → ℝ) :=
  LinearMap.funLeft ℝ ℝ (Subtype.val : J → ι) ∘ₗ U.subtype

/-- Definitional unfolding of `BooleanFunction.coordRestrict`. -/
lemma coordRestrict_def {ι : Type*} (U : Submodule ℝ (ι → ℝ)) (J : Finset ι) :
    coordRestrict U J = LinearMap.funLeft ℝ ℝ (Subtype.val : J → ι) ∘ₗ U.subtype := rfl

/-- Pointwise evaluation of `BooleanFunction.coordRestrict`. -/
@[simp, grind =] lemma coordRestrict_apply {ι : Type*} (U : Submodule ℝ (ι → ℝ))
    (J : Finset ι) (u : U) (j : J) : coordRestrict U J u j = u.val j.val := rfl

/-- Every linear subspace $U \le \mathbb{R}^\iota$ on a finite index set $\iota$ admits a subset
$J \subseteq \iota$ of cardinality $|J| = \dim_{\mathbb{R}} U$ such that the coordinate
restriction $\pi_J : U \to \mathbb{R}^J$ is a linear isomorphism. -/
theorem exists_finset_bijective_coordRestrict {ι : Type*} [Finite ι]
    (U : Submodule ℝ (ι → ℝ)) :
    ∃ J : Finset ι, J.card = Module.finrank ℝ U ∧ Function.Bijective (coordRestrict U J) := by
  classical
  have := Fintype.ofFinite ι
  let φ : ι → Module.Dual ℝ U := fun i ↦ LinearMap.proj i ∘ₗ U.subtype
  have hco : (Submodule.span ℝ (Set.range φ)).dualCoannihilator = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro u hu; rw [Submodule.mem_dualCoannihilator] at hu
    ext i; exact hu (φ i) (Submodule.subset_span ⟨i, rfl⟩)
  have htop : Submodule.span ℝ (Set.range φ) = ⊤ := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℝ (Set.range φ)),
      hco, Submodule.dualAnnihilator_bot]
  obtain ⟨b, _, _, hb_span, hb_li⟩ :=
    exists_linearIndepOn_extension (linearIndepOn_empty ℝ φ) (Set.empty_subset Set.univ)
  let J : Finset ι := b.toFinset
  have hspan_J : Submodule.span ℝ (Set.range fun j : J ↦ φ j.val) = ⊤ := by
    rw [eq_top_iff, ← htop, Submodule.span_le]; rintro _ ⟨i, rfl⟩
    exact Submodule.span_mono (by rintro _ ⟨j, hj, rfl⟩; exact ⟨⟨j, Set.mem_toFinset.mpr hj⟩, rfl⟩)
      (hb_span ⟨i, Set.mem_univ i, rfl⟩)
  have hli_J : LinearIndependent ℝ (fun j : J ↦ φ j.val) := by
    change LinearIndependent ℝ ((fun x : b ↦ φ x.val) ∘ fun j : J ↦ ⟨j.val,
      Set.mem_toFinset.mp j.property⟩)
    exact hb_li.linearIndependent.comp _ fun _ _ hj ↦ Subtype.ext (Subtype.mk.inj hj)
  let B : Module.Basis J ℝ (Module.Dual ℝ U) := Module.Basis.mk hli_J (le_of_eq hspan_J.symm)
  have hcard : J.card = Module.finrank ℝ U := by
    rw [← Subspace.dual_finrank_eq (K := ℝ) (V := U), Module.finrank_eq_card_basis B,
      Fintype.card_coe]
  have hinj : Function.Injective (coordRestrict U J) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro u hu
    have hvan : ∀ j : J, φ j.val u = 0 := fun j ↦ congr_fun (LinearMap.mem_ker.mp hu) j
    have hall : ∀ ψ ∈ Submodule.span ℝ (Set.range fun j : J ↦ φ j.val), ψ u = 0 := fun ψ hψ ↦ by
      induction hψ using Submodule.span_induction with
      | mem _ h => rcases h with ⟨j, rfl⟩; exact hvan j
      | zero => simp | add _ _ _ _ hx hy => simp [hx, hy] | smul _ _ _ hx => simp [hx]
    ext i; exact hall (φ i) (hspan_J.symm ▸ Submodule.mem_top)
  have hdim : Module.finrank ℝ U = Module.finrank ℝ (J → ℝ) := by
    rw [← hcard, Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  exact ⟨J, hcard, hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- Every linear subspace $U \le \mathbb{R}^\iota$ on a finite index set $\iota$ contains at most
$2^{\dim_{\mathbb{R}} U}$ sign vectors from $\{-1, +1\}^\iota$. -/
theorem card_signCube_mem_submodule_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Submodule ℝ (ι → ℝ)) [DecidablePred fun x : ι → Bool ↦ boolSignVec x ∈ U] :
    (Finset.univ.filter fun x : ι → Bool ↦ boolSignVec x ∈ U).card ≤ 2 ^ Module.finrank ℝ U := by
  classical
  obtain ⟨J, hJ_card, hbij⟩ := exists_finset_bijective_coordRestrict U
  let S := Finset.univ.filter fun x : ι → Bool ↦ boolSignVec x ∈ U
  let projBool : (ι → Bool) → (J → Bool) := fun x j ↦ x j.val
  have hinj : Set.InjOn projBool (S : Set (ι → Bool)) := fun x hx y hy hxy ↦ by
    have hcr : coordRestrict U J ⟨boolSignVec x, (Finset.mem_filter.mp hx).2⟩ =
        coordRestrict U J ⟨boolSignVec y, (Finset.mem_filter.mp hy).2⟩ := by
      ext j; have hj := congr_fun hxy j; dsimp only [projBool] at hj
      simp only [coordRestrict_apply, boolSignVec_apply, hj]
    exact boolSignVec_injective (congr_arg Subtype.val (hbij.1 hcr))
  calc S.card = (S.image projBool).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (J → Bool)).card := Finset.card_le_univ _
    _ = 2 ^ Module.finrank ℝ U := by simp [hJ_card]

/-- The positive half-cube $Q_+^d := \{v \in \{-1, +1\}^d \mid v_0 = +1\}$ ($0$th coordinate $+1$,
empty when $d = 0$). -/
noncomputable def posSignHalfCube (d : ℕ) : Finset (Fin d → ℝ) := by
  classical exact (Finset.univ.filter fun x : Fin d → Bool ↦
    ∃ h : 0 < d, x ⟨0, h⟩ = true).image boolSignVec

/-- Definitional unfolding of `BooleanFunction.posSignHalfCube`. -/
lemma posSignHalfCube_def (d : ℕ) : posSignHalfCube d = by
    classical exact (Finset.univ.filter fun x : Fin d → Bool ↦
      ∃ h : 0 < d, x ⟨0, h⟩ = true).image boolSignVec := rfl

/-- Membership characterization for `BooleanFunction.posSignHalfCube`. -/
@[simp, grind =] lemma mem_posSignHalfCube {d : ℕ} {v : Fin d → ℝ} :
    v ∈ posSignHalfCube d ↔ (∃ h : 0 < d, v ⟨0, h⟩ = 1) ∧ v ∈ Set.range (@boolSignVec (Fin d)) := by
  classical rw [posSignHalfCube_def, Finset.mem_image]; refine ⟨?_, ?_⟩
  · rintro ⟨x, hx, rfl⟩; obtain ⟨hpos, hx0⟩ := (Finset.mem_filter.mp hx).2
    exact ⟨⟨hpos, by simp [boolSignVec_apply, hx0]⟩, x, rfl⟩
  · rintro ⟨⟨hpos, hv0⟩, x, rfl⟩
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hpos, ?_⟩, rfl⟩
    rw [boolSignVec_apply] at hv0; cases hx0 : x ⟨0, hpos⟩
    · simp only [hx0, Bool.false_eq_true, ↓reduceIte] at hv0; norm_num at hv0
    · rfl

/-- For $d \ge 1$, the positive half-cube `BooleanFunction.posSignHalfCube` has cardinality
$2^{d - 1}$. -/
theorem card_posSignHalfCube {d : ℕ} (hd : 1 ≤ d) : (posSignHalfCube d).card = 2 ^ (d - 1) := by
  classical
  let i₀ : Fin d := ⟨0, hd⟩
  let F := Finset.univ.filter fun x : Fin d → Bool ↦ x i₀ = true
  let e : ↥F ≃ ({j : Fin d // j ≠ i₀} → Bool) :=
    { toFun := fun x j ↦ x.val j.val
      invFun := fun y ↦ ⟨fun j ↦ if h : j = i₀ then true else y ⟨j, h⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (funext fun j ↦ by
        by_cases hj : j = i₀ <;> simp [hj, (Finset.mem_filter.mp hx).2])
      right_inv := fun y ↦ funext fun ⟨j, hj⟩ ↦ by simp [hj] }
  have hfilt : (Finset.univ.filter fun x : Fin d → Bool ↦ ∃ h : 0 < d, x ⟨0, h⟩ = true) = F := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, F, i₀]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hd, h⟩⟩
  rw [posSignHalfCube_def, Finset.card_image_of_injective _ boolSignVec_injective, hfilt,
    ← Fintype.card_coe F, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_subtype_compl (fun j : Fin d ↦ j = i₀), Fintype.card_fin, Fintype.card_subtype_eq]

/-- For $d \ge 1$ and any subspace $U \le \mathbb{R}^d$, twice the number of sign vectors of
`BooleanFunction.posSignHalfCube` in $U$ equals the number of $\pm 1$ vectors in $U$. -/
theorem two_mul_card_posSignHalfCube_mem_submodule {d : ℕ} (hd : 1 ≤ d)
    (U : Submodule ℝ (Fin d → ℝ)) [DecidablePred fun v : Fin d → ℝ ↦ v ∈ U]
    [DecidablePred fun x : Fin d → Bool ↦ boolSignVec x ∈ U] :
    2 * ((posSignHalfCube d).filter fun v ↦ v ∈ U).card =
      (Finset.univ.filter fun x : Fin d → Bool ↦ boolSignVec x ∈ U).card := by
  classical
  let i₀ : Fin d := ⟨0, hd⟩
  let S := Finset.univ.filter fun x : Fin d → Bool ↦ boolSignVec x ∈ U
  let V := (posSignHalfCube d).filter fun v ↦ v ∈ U
  let Spos := S.filter fun x ↦ x i₀ = true; let Sneg := S.filter fun x ↦ x i₀ = false
  have hSpos_eq : Spos.card = V.card := by
    refine Finset.card_bij (fun x _ ↦ boolSignVec x) ?_ (fun _ _ _ _ h ↦ boolSignVec_injective h) ?_
    · intro x hx; exact Finset.mem_filter.mpr ⟨mem_posSignHalfCube.mpr
        ⟨⟨hd, by rw [boolSignVec_apply, (Finset.mem_filter.mp hx).2]; simp⟩, x, rfl⟩,
        (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2⟩
    · intro v hv
      rcases mem_posSignHalfCube.mp (Finset.mem_filter.mp hv).1 with ⟨⟨_, hv0⟩, x, rfl⟩
      have hx0 : x i₀ = true := by
        rw [boolSignVec_apply] at hv0; cases h : x i₀
        · simp only [i₀, h, Bool.false_eq_true, ↓reduceIte] at hv0; norm_num at hv0
        · rfl
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x,
        (Finset.mem_filter.mp hv).2⟩, hx0⟩, rfl⟩
  have hSneg_eq : Sneg.card = Spos.card := by
    refine Finset.card_bij (fun x _ ↦ boolAntipode x) ?_
      (fun _ _ _ _ h ↦ (boolAntipodeEquiv (Fin d)).injective h) ?_
    · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (boolSignVec_boolAntipode x).symm ▸ U.neg_mem
          (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2⟩,
        by rw [boolAntipode_apply, (Finset.mem_filter.mp hx).2]; rfl⟩
    · intro y hy; exact ⟨boolAntipode y, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (boolSignVec_boolAntipode y).symm ▸ U.neg_mem
          (Finset.mem_filter.mp (Finset.mem_filter.mp hy).1).2⟩,
        by rw [boolAntipode_apply, (Finset.mem_filter.mp hy).2]; rfl⟩, boolAntipode_boolAntipode y⟩
  have hpart : Spos.card + Sneg.card = S.card := by
    rw [show Sneg = S.filter (fun x ↦ ¬ x i₀ = true) from by ext x; simp [Sneg]]
    exact Finset.card_filter_add_card_filter_not (s := S) (fun x ↦ x i₀ = true)
  rw [← show S.card = (Finset.univ.filter fun x : Fin d → Bool ↦ boolSignVec x ∈ U).card from
      congr_arg Finset.card (by ext x; simp [S]),
    ← show V.card = (Finset.filter (fun v ↦ v ∈ U) (posSignHalfCube d)).card from
      congr_arg Finset.card (by ext v; simp [V]), ← hpart, hSneg_eq, ← hSpos_eq]; omega

/-- For $d \ge 1$ and any subspace $U \le \mathbb{R}^d$, twice the number of vectors of
`BooleanFunction.posSignHalfCube` in $U$ is at most $2^{\dim_{\mathbb{R}} U}$. -/
theorem two_mul_card_posSignHalfCube_mem_submodule_le {d : ℕ} (hd : 1 ≤ d)
    (U : Submodule ℝ (Fin d → ℝ)) [DecidablePred fun v : Fin d → ℝ ↦ v ∈ U] :
    2 * ((posSignHalfCube d).filter fun v ↦ v ∈ U).card ≤ 2 ^ Module.finrank ℝ U := by
  classical
  rw [two_mul_card_posSignHalfCube_mem_submodule hd U]
  exact card_signCube_mem_submodule_le U

/-- Every subspace $U \le \mathbb{R}^d$ spanned by a subset of the sign cube $\{-1, +1\}^d$ is
spanned by its intersection with `BooleanFunction.posSignHalfCube`. -/
theorem submodule_eq_span_posSignHalfCube {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS : S ⊆ Set.range (@boolSignVec (Fin d))) :
    Submodule.span ℝ S =
      Submodule.span ℝ {v : Fin d → ℝ | v ∈ posSignHalfCube d ∧ v ∈ Submodule.span ℝ S} := by
  refine le_antisymm (Submodule.span_le.mpr fun v hv ↦ ?_) (Submodule.span_le.mpr fun _ hv ↦ hv.2)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [Subsingleton.elim v 0]; exact Submodule.zero_mem _
  · rcases hS hv with ⟨x, rfl⟩
    have hv_mem : boolSignVec x ∈ Submodule.span ℝ S := Submodule.subset_span hv
    cases hx0 : x ⟨0, hd⟩
    · have hanti : boolSignVec (boolAntipode x) ∈ posSignHalfCube d := mem_posSignHalfCube.mpr
        ⟨⟨hd, by rw [boolSignVec_apply, boolAntipode_apply, hx0]; simp⟩, boolAntipode x, rfl⟩
      rw [← neg_neg (boolSignVec x), ← boolSignVec_boolAntipode]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨hanti,
        by rw [boolSignVec_boolAntipode]; exact Submodule.neg_mem _ hv_mem⟩)
    · exact Submodule.subset_span ⟨mem_posSignHalfCube.mpr
        ⟨⟨hd, by rw [boolSignVec_apply, hx0]; simp⟩, x, rfl⟩, hv_mem⟩

end SubspaceSignCube

/-! ### Central Hyperplane Sign-Vector Splitting and Subspace Lower Bound -/

section HyperplaneRegions

/-- Dot-product orthogonal complement $S^\perp := \{w \in \mathbb{R}^\iota \mid \forall s \in S,\,
\langle w, s \rangle = 0\}$. -/
def dotOrtho {ι : Type*} [Fintype ι] (S : Set (ι → ℝ)) : Submodule ℝ (ι → ℝ) where
  carrier := {w | ∀ s ∈ S, w ⬝ᵥ s = 0}
  add_mem' hx hy s hs := by simp [add_dotProduct, hx s hs, hy s hs]
  zero_mem' _ _ := by simp
  smul_mem' _ _ hx s hs := by simp [smul_dotProduct, hx s hs]

/-- Definitional unfolding of `BooleanFunction.dotOrtho`. -/
lemma dotOrtho_def {ι : Type*} [Fintype ι] (S : Set (ι → ℝ)) :
    (dotOrtho S : Set (ι → ℝ)) = {w | ∀ s ∈ S, w ⬝ᵥ s = 0} := rfl

/-- Membership characterization for `BooleanFunction.dotOrtho`. -/
@[simp, grind =] lemma mem_dotOrtho {ι : Type*} [Fintype ι] {S : Set (ι → ℝ)} {w : ι → ℝ} :
    w ∈ dotOrtho S ↔ ∀ s ∈ S, w ⬝ᵥ s = 0 := Iff.rfl

private def dotDualEquiv (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (ι → ℝ) ≃ₗ[ℝ] Module.Dual ℝ (ι → ℝ) where
  toFun v :=
    { toFun := fun w ↦ w ⬝ᵥ v, map_add' := fun w₁ w₂ ↦ add_dotProduct w₁ w₂ v,
      map_smul' := fun c w ↦ smul_dotProduct c w v }
  invFun φ i := φ (Pi.single i 1)
  left_inv v := funext fun i ↦ by simp [dotProduct, Pi.single_apply]
  right_inv φ := LinearMap.ext fun w ↦ by
    have hw : w = ∑ i : ι, w i • Pi.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    change w ⬝ᵥ (fun i ↦ φ (Pi.single i 1)) = φ w
    conv_rhs => rw [hw]
    simp [map_sum, map_smul, dotProduct]
  map_add' _ _ := LinearMap.ext fun _ ↦ by simp [dotProduct_add]
  map_smul' _ _ := LinearMap.ext fun _ ↦ by simp [dotProduct_smul]

/-- Double dot-product orthogonal complement recovers a linear subspace $U \le \mathbb{R}^\iota$. -/
theorem dotOrtho_dotOrtho {ι : Type*} [Fintype ι] (U : Submodule ℝ (ι → ℝ)) :
    dotOrtho (dotOrtho (U : Set (ι → ℝ)) : Set (ι → ℝ)) = U := by
  classical
  let e := dotDualEquiv ι
  have h1 : dotOrtho (U : Set (ι → ℝ)) = U.dualAnnihilator.comap e.toLinearMap := by
    ext v; simp only [mem_dotOrtho, Submodule.mem_comap, Submodule.mem_dualAnnihilator,
      LinearEquiv.coe_toLinearMap]
    exact ⟨fun hv u hu ↦ (dotProduct_comm u v).trans (hv u hu),
      fun hv u hu ↦ (dotProduct_comm v u).trans (hv u hu)⟩
  have h2 : dotOrtho (dotOrtho (U : Set (ι → ℝ)) : Set (ι → ℝ)) =
      ((dotOrtho (U : Set (ι → ℝ))).map e.toLinearMap).dualCoannihilator := by
    ext w; simp only [mem_dotOrtho, Submodule.mem_dualCoannihilator, Submodule.mem_map,
      LinearEquiv.coe_toLinearMap]
    exact ⟨fun hw _ ⟨v, hv, hve⟩ ↦ hve ▸ hw v hv, fun hw v hv ↦ hw (e v) ⟨v, hv, rfl⟩⟩
  rw [h2, h1, Submodule.map_comap_eq_self
    (by rw [LinearMap.range_eq_top.mpr e.surjective]; exact le_top)]
  exact Subspace.dualAnnihilator_dualCoannihilator_eq

/-- The finite family $\mathcal{F}(W, A) := \{W \cap \bigcap_{a \in S} a^\perp \mid
S \subseteq A\}$ of intersection flats of $A$ inside $W$. -/
noncomputable def hyperplaneFlats {ι : Type*} [Fintype ι]
    (W : Submodule ℝ (ι → ℝ)) (A : Finset (ι → ℝ)) : Finset (Submodule ℝ (ι → ℝ)) := by
  classical exact A.powerset.image fun S : Finset (ι → ℝ) ↦ W ⊓ dotOrtho (S : Set (ι → ℝ))

/-- Definitional unfolding of `BooleanFunction.hyperplaneFlats`. -/
lemma hyperplaneFlats_def {ι : Type*} [Fintype ι] (W : Submodule ℝ (ι → ℝ))
    (A : Finset (ι → ℝ)) : hyperplaneFlats W A = by
      classical
      exact A.powerset.image fun S : Finset (ι → ℝ) ↦ W ⊓ dotOrtho (S : Set (ι → ℝ)) := rfl

/-- Membership characterization for `BooleanFunction.hyperplaneFlats`. -/
@[simp, grind =] lemma mem_hyperplaneFlats {ι : Type*} [Fintype ι]
    {W : Submodule ℝ (ι → ℝ)} {A : Finset (ι → ℝ)} {F : Submodule ℝ (ι → ℝ)} :
    F ∈ hyperplaneFlats W A ↔ ∃ S : Finset (ι → ℝ), S ⊆ A ∧ F = W ⊓ dotOrtho (S : Set (ι → ℝ)) := by
  classical rw [hyperplaneFlats_def, Finset.mem_image]
  exact ⟨fun ⟨S, hS, hF⟩ ↦ ⟨S, Finset.mem_powerset.mp hS, hF.symm⟩,
    fun ⟨S, hS, hF⟩ ↦ ⟨S, Finset.mem_powerset.mpr hS, hF.symm⟩⟩

/-- The finite set $\mathcal{R}_W(A)$ of strict sign vectors $(\mathrm{sgn}\langle w, a
\rangle)_{a \in A}$ realized by vectors $w \in W$ avoiding all hyperplanes $a^\perp$ ($a \in A$). -/
noncomputable def hyperplaneRegions {ι : Type*} [Fintype ι]
    (W : Submodule ℝ (ι → ℝ)) (A : Finset (ι → ℝ)) : Finset (↥A → Bool) := by
  classical exact Finset.univ.filter fun r : ↥A → Bool ↦
    ∃ w ∈ W, (∀ a ∈ A, w ⬝ᵥ a ≠ 0) ∧ ∀ a : ↥A, r a = decide (0 < w ⬝ᵥ a.val)

/-- Definitional unfolding of `BooleanFunction.hyperplaneRegions`. -/
lemma hyperplaneRegions_def {ι : Type*} [Fintype ι] (W : Submodule ℝ (ι → ℝ))
    (A : Finset (ι → ℝ)) : hyperplaneRegions W A = by
      classical exact Finset.univ.filter fun r : ↥A → Bool ↦
        ∃ w ∈ W, (∀ a ∈ A, w ⬝ᵥ a ≠ 0) ∧ ∀ a : ↥A, r a = decide (0 < w ⬝ᵥ a.val) := rfl

/-- Membership characterization for `BooleanFunction.hyperplaneRegions`. -/
@[simp, grind =] lemma mem_hyperplaneRegions {ι : Type*} [Fintype ι]
    {W : Submodule ℝ (ι → ℝ)} {A : Finset (ι → ℝ)} {r : ↥A → Bool} :
    r ∈ hyperplaneRegions W A ↔
      ∃ w ∈ W, (∀ a ∈ A, w ⬝ᵥ a ≠ 0) ∧ ∀ a : ↥A, r a = decide (0 < w ⬝ᵥ a.val) := by
  classical rw [hyperplaneRegions_def, Finset.mem_filter]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨Finset.mem_univ r, h⟩⟩

private lemma finrank_inf_dotOrtho_singleton_add_one {ι : Type*} [Fintype ι]
    {W : Submodule ℝ (ι → ℝ)} {a : ι → ℝ} (ha : ∃ w ∈ W, w ⬝ᵥ a ≠ 0) :
    Module.finrank ℝ (↥(W ⊓ dotOrtho ({a} : Set (ι → ℝ)))) + 1 = Module.finrank ℝ W := by
  let φ : W →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ w.val ⬝ᵥ a, map_add' := fun w₁ w₂ ↦ add_dotProduct w₁.val w₂.val a,
      map_smul' := fun c w ↦ smul_dotProduct c w.val a }
  have hφ : φ ≠ 0 := fun h0 ↦ by
    rcases ha with ⟨w, hwW, hwa⟩; exact hwa (LinearMap.congr_fun h0 ⟨w, hwW⟩)
  have hker_eq : (LinearMap.ker φ).map W.subtype = W ⊓ dotOrtho ({a} : Set (ι → ℝ)) := by
    ext x; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype,
      Submodule.mem_inf, mem_dotOrtho, Set.mem_singleton_iff, φ]
    exact ⟨fun ⟨⟨w, hwW⟩, hwa, hwx⟩ ↦ ⟨hwx ▸ hwW, fun _ hs ↦ hs ▸ hwx ▸ hwa⟩,
      fun ⟨hxW, hxa⟩ ↦ ⟨⟨x, hxW⟩, hxa a rfl, rfl⟩⟩
  have hrank :=
    (Submodule.equivMapOfInjective W.subtype Subtype.val_injective (LinearMap.ker φ)).finrank_eq
  rw [hker_eq] at hrank; rw [← hrank]; exact Module.Dual.finrank_ker_add_one_of_ne_zero hφ

private lemma exists_sign_preserving_step {ι : Type*} [Fintype ι]
    (A' : Finset (ι → ℝ)) (v u : ι → ℝ) (hv : ∀ a ∈ A', v ⬝ᵥ a ≠ 0) :
    ∃ t : ℝ, 0 < t ∧
      (∀ a ∈ A', (v + t • u) ⬝ᵥ a ≠ 0 ∧ (0 < (v + t • u) ⬝ᵥ a ↔ 0 < v ⬝ᵥ a)) ∧
      (∀ a ∈ A', (v - t • u) ⬝ᵥ a ≠ 0 ∧ (0 < (v - t • u) ⬝ᵥ a ↔ 0 < v ⬝ᵥ a)) := by
  have haux : ∀ x y : ℝ, x ≠ 0 → |y - x| < |x| → y ≠ 0 ∧ (0 < y ↔ 0 < x) := fun x y hx hlt ↦ by
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · rw [abs_of_neg hneg] at hlt; have hy : y < 0 := by linarith [(abs_lt.mp hlt).2]
      exact ⟨ne_of_lt hy, ⟨fun _ ↦ by linarith, fun _ ↦ by linarith⟩⟩
    · rw [abs_of_pos hpos] at hlt; have hy : 0 < y := by linarith [(abs_lt.mp hlt).1]
      exact ⟨ne_of_gt hy, ⟨fun _ ↦ hpos, fun _ ↦ hy⟩⟩
  by_cases hne : A'.Nonempty
  · let t : ℝ := (A'.inf' hne fun a ↦ |v ⬝ᵥ a| / (|u ⬝ᵥ a| + 1)) / 2
    have ht_pos : 0 < t := half_pos ((Finset.lt_inf'_iff _).mpr fun a ha ↦
      div_pos (abs_pos.mpr (hv a ha)) (by positivity))
    have ht_bound : ∀ a ∈ A', t * |u ⬝ᵥ a| < |v ⬝ᵥ a| := fun a ha ↦ by
      have hle : 2 * t ≤ |v ⬝ᵥ a| / (|u ⬝ᵥ a| + 1) := by
        have := Finset.inf'_le (fun a ↦ |v ⬝ᵥ a| / (|u ⬝ᵥ a| + 1)) ha; dsimp only [t]; linarith
      have hmul : 2 * t * (|u ⬝ᵥ a| + 1) ≤ |v ⬝ᵥ a| := (le_div_iff₀ (by positivity)).mp hle
      nlinarith [abs_nonneg (u ⬝ᵥ a)]
    refine ⟨t, ht_pos, fun a ha ↦ haux _ _ (hv a ha) ?_, fun a ha ↦ haux _ _ (hv a ha) ?_⟩
    · rw [add_dotProduct, smul_dotProduct, smul_eq_mul, add_sub_cancel_left, abs_mul,
        abs_of_pos ht_pos]; exact ht_bound a ha
    · rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, sub_sub_cancel_left, abs_neg, abs_mul,
        abs_of_pos ht_pos]; exact ht_bound a ha
  · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
    exact ⟨1, zero_lt_one, fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ h ↦ (Finset.notMem_empty _ h).elim⟩

private lemma dotOrtho_insert {ι : Type*} [Fintype ι] (a : ι → ℝ) (S : Set (ι → ℝ)) :
    dotOrtho (insert a S) = dotOrtho ({a} : Set (ι → ℝ)) ⊓ dotOrtho S := by
  ext w; simp [Set.mem_insert_iff]

private lemma hyperplaneFlats_insert_eq_of_mem_eq {ι : Type*} [Fintype ι]
    (W : Submodule ℝ (ι → ℝ)) (A' : Finset (ι → ℝ)) {a₀ a₁ : ι → ℝ} (ha₁ : a₁ ∈ A')
    (h_eq : W ⊓ dotOrtho ({a₁} : Set (ι → ℝ)) = W ⊓ dotOrtho ({a₀} : Set (ι → ℝ))) :
    hyperplaneFlats W (insert a₀ A') = hyperplaneFlats W A' := by
  classical ext F; simp only [mem_hyperplaneFlats]
  refine ⟨?_, fun ⟨S, hS, hF⟩ ↦ ⟨S, Finset.Subset.trans hS (Finset.subset_insert a₀ A'), hF⟩⟩
  rintro ⟨S, hS, rfl⟩; by_cases ha₀S : a₀ ∈ S
  · refine ⟨insert a₁ (S.erase a₀), Finset.insert_subset_iff.mpr ⟨ha₁, fun x hx ↦
      (Finset.mem_insert.mp (hS (Finset.mem_of_mem_erase hx))).elim
        (fun h ↦ absurd h (Finset.ne_of_mem_erase hx)) id⟩, ?_⟩
    have hS_eq : dotOrtho (S : Set (ι → ℝ)) =
        dotOrtho ({a₀} : Set (ι → ℝ)) ⊓ dotOrtho ((S.erase a₀ : Finset _) : Set (ι → ℝ)) := by
      rw [← dotOrtho_insert, ← Finset.coe_insert, Finset.insert_erase ha₀S]
    rw [Finset.coe_insert, dotOrtho_insert, ← inf_assoc, h_eq, hS_eq, inf_assoc]
  · exact ⟨S, fun x hx ↦ (Finset.mem_insert.mp (hS hx)).elim (fun h ↦ absurd (h ▸ hx) ha₀S) id, rfl⟩

private lemma hyperplaneFlats_insert_subset {ι : Type*} [Fintype ι]
    (W : Submodule ℝ (ι → ℝ)) (A' : Finset (ι → ℝ)) (a₀ : ι → ℝ) :
    hyperplaneFlats W (insert a₀ A') ⊆
      hyperplaneFlats W A' ∪ hyperplaneFlats (W ⊓ dotOrtho ({a₀} : Set (ι → ℝ))) A' := by
  classical intro F hF; rcases mem_hyperplaneFlats.mp hF with ⟨S, hS, rfl⟩
  rw [Finset.mem_union, mem_hyperplaneFlats, mem_hyperplaneFlats]; by_cases ha₀S : a₀ ∈ S
  · right; refine ⟨S.erase a₀, fun x hx ↦ (Finset.mem_insert.mp
      (hS (Finset.mem_of_mem_erase hx))).elim (fun h ↦ absurd h (Finset.ne_of_mem_erase hx)) id, ?_⟩
    have hS_eq : dotOrtho (S : Set (ι → ℝ)) =
        dotOrtho ({a₀} : Set (ι → ℝ)) ⊓ dotOrtho ((S.erase a₀ : Finset _) : Set (ι → ℝ)) := by
      rw [← dotOrtho_insert, ← Finset.coe_insert, Finset.insert_erase ha₀S]
    rw [hS_eq, inf_assoc]
  · left; exact ⟨S, fun x hx ↦ (Finset.mem_insert.mp (hS hx)).elim
      (fun h ↦ absurd (h ▸ hx) ha₀S) id, rfl⟩

private lemma mem_hyperplaneRegions_insert_of_step {ι : Type*} [Fintype ι]
    {W : Submodule ℝ (ι → ℝ)} {A' : Finset (ι → ℝ)} {a₀ : ι → ℝ} {v w : ι → ℝ}
    (hvW : v ∈ W) (hva₀ : v ⬝ᵥ a₀ ≠ 0)
    (hv_step : ∀ a ∈ A', v ⬝ᵥ a ≠ 0 ∧ (0 < v ⬝ᵥ a ↔ 0 < w ⬝ᵥ a))
    {r' : ↥A' → Bool} (heval : ∀ a : ↥A', r' a = decide (0 < w ⬝ᵥ a.val)) :
    (fun a : ↥(insert a₀ A') ↦ decide (0 < v ⬝ᵥ a.val)) ∈
      (hyperplaneRegions W (insert a₀ A')).filter
        (fun r ↦ (fun a : ↥A' ↦ r ⟨a.val, Finset.mem_insert_of_mem a.property⟩) = r') := by
  classical
  exact Finset.mem_filter.mpr ⟨mem_hyperplaneRegions.mpr ⟨v, hvW, fun a ha ↦
    (Finset.mem_insert.mp ha).elim (fun h ↦ h ▸ hva₀) (fun haA' ↦ (hv_step a haA').1),
    fun _ ↦ rfl⟩, funext fun a ↦ by
      rw [heval a, decide_eq_decide]
      exact (hv_step a.val a.property).2⟩

private lemma hyperplaneRegions_insert_split {ι : Type*} [Fintype ι]
    (W : Submodule ℝ (ι → ℝ)) (A' : Finset (ι → ℝ)) (a₀ : ι → ℝ) (ha₀W : ∃ w ∈ W, w ⬝ᵥ a₀ ≠ 0) :
    (hyperplaneRegions W A').card +
      (hyperplaneRegions (W ⊓ dotOrtho ({a₀} : Set (ι → ℝ))) A').card ≤
      (hyperplaneRegions W (insert a₀ A')).card := by
  classical
  let H := W ⊓ dotOrtho ({a₀} : Set (ι → ℝ))
  let res : (↥(insert a₀ A') → Bool) → (↥A' → Bool) :=
    fun r a ↦ r ⟨a.val, Finset.mem_insert_of_mem a.property⟩
  have hReg_H_sub : hyperplaneRegions H A' ⊆ hyperplaneRegions W A' := fun r' hr' ↦ by
    rcases mem_hyperplaneRegions.mp hr' with ⟨h, hhH, hne, heval⟩
    exact mem_hyperplaneRegions.mpr ⟨h, hhH.1, hne, heval⟩
  obtain ⟨u₀, hu₀W, hu₀_ne⟩ := ha₀W
  obtain ⟨u, huW, hu_pos⟩ : ∃ u ∈ W, 0 < u ⬝ᵥ a₀ :=
    (lt_or_gt_of_ne hu₀_ne).elim (fun h ↦ ⟨-u₀, W.neg_mem hu₀W, by rw [neg_dotProduct]; linarith⟩)
      (fun h ↦ ⟨u₀, hu₀W, h⟩)
  have hmaps : ∀ r ∈ hyperplaneRegions W (insert a₀ A'), res r ∈ hyperplaneRegions W A' :=
    fun r hr ↦ by
      rcases mem_hyperplaneRegions.mp hr with ⟨w, hwW, hne, heval⟩
      exact mem_hyperplaneRegions.mpr ⟨w, hwW, fun a ha ↦ hne a (Finset.mem_insert_of_mem ha),
        fun a ↦ heval ⟨a.val, Finset.mem_insert_of_mem a.property⟩⟩
  have hfib1 : ∀ r' ∈ hyperplaneRegions W A',
      1 ≤ ((hyperplaneRegions W (insert a₀ A')).filter fun r ↦ res r = r').card := fun r' hr' ↦ by
    rcases mem_hyperplaneRegions.mp hr' with ⟨w, hwW, hne, heval⟩
    rw [Nat.succ_le_iff, Finset.card_pos]; by_cases hwa₀ : w ⬝ᵥ a₀ = 0
    · obtain ⟨t, ht_pos, hstep, _⟩ := exists_sign_preserving_step A' w u hne
      have hva₀ : (w + t • u) ⬝ᵥ a₀ ≠ 0 := by
        rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hwa₀, zero_add]
        exact (mul_pos ht_pos hu_pos).ne'
      exact ⟨_, mem_hyperplaneRegions_insert_of_step
        (W.add_mem hwW (W.smul_mem t huW)) hva₀ hstep heval⟩
    · exact ⟨_, mem_hyperplaneRegions_insert_of_step hwW hwa₀
        (fun a ha ↦ ⟨hne a ha, Iff.rfl⟩) heval⟩
  have hfib2 : ∀ r' ∈ hyperplaneRegions H A',
      2 ≤ ((hyperplaneRegions W (insert a₀ A')).filter fun r ↦ res r = r').card := fun r' hr' ↦ by
    rcases mem_hyperplaneRegions.mp hr' with ⟨h, hhH, hne, heval⟩
    have hha₀ : h ⬝ᵥ a₀ = 0 := hhH.2 a₀ rfl
    obtain ⟨t, ht_pos, hstep_add, hstep_sub⟩ := exists_sign_preserving_step A' h u hne
    have hp : 0 < (h + t • u) ⬝ᵥ a₀ := by
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hha₀, zero_add]; exact mul_pos ht_pos hu_pos
    have hn : (h - t • u) ⬝ᵥ a₀ < 0 := by
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, hha₀, zero_sub]
      linarith [mul_pos ht_pos hu_pos]
    have hmem_pos := mem_hyperplaneRegions_insert_of_step (W.add_mem hhH.1 (W.smul_mem t huW))
      (ne_of_gt hp) hstep_add heval
    have hmem_neg := mem_hyperplaneRegions_insert_of_step (W.sub_mem hhH.1 (W.smul_mem t huW))
      (ne_of_lt hn) hstep_sub heval
    have hne_r : (fun a : ↥(insert a₀ A') ↦ decide (0 < (h + t • u) ⬝ᵥ a.val)) ≠
        fun a : ↥(insert a₀ A') ↦ decide (0 < (h - t • u) ⬝ᵥ a.val) := fun heq ↦ by
      have h0 := congr_fun heq ⟨a₀, Finset.mem_insert_self a₀ A'⟩
      rw [decide_eq_true hp, decide_eq_false (not_lt.mpr hn.le)] at h0; exact absurd h0 (by decide)
    exact (Finset.card_pair hne_r).symm.trans_le (Finset.card_le_card fun r hr ↦
      (Finset.mem_insert.mp hr).elim
        (fun h ↦ h ▸ hmem_pos) (fun h ↦ (Finset.mem_singleton.mp h) ▸ hmem_neg))
  have hcard_sum : (hyperplaneRegions W (insert a₀ A')).card = ∑ r' ∈ hyperplaneRegions H A',
      ((hyperplaneRegions W (insert a₀ A')).filter fun r ↦ res r = r').card +
      ∑ r' ∈ hyperplaneRegions W A' \ hyperplaneRegions H A',
        ((hyperplaneRegions W (insert a₀ A')).filter fun r ↦ res r = r').card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := res) (s := hyperplaneRegions W (insert a₀ A'))
      (t := hyperplaneRegions W A') hmaps, ← Finset.sum_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset hReg_H_sub]
  have h1 : 2 * (hyperplaneRegions H A').card ≤ ∑ r' ∈ hyperplaneRegions H A',
      ((hyperplaneRegions W (insert a₀ A')).filter fun r ↦ res r = r').card :=
    (by simp [mul_comm] : 2 * (hyperplaneRegions H A').card =
      ∑ _r' ∈ hyperplaneRegions H A', 2).trans_le (Finset.sum_le_sum hfib2)
  have h2 : (hyperplaneRegions W A' \ hyperplaneRegions H A').card ≤
      ∑ r' ∈ hyperplaneRegions W A' \ hyperplaneRegions H A',
        ((hyperplaneRegions W (insert a₀ A')).filter fun r ↦ res r = r').card :=
    (by simp : (hyperplaneRegions W A' \ hyperplaneRegions H A').card =
      ∑ _r' ∈ hyperplaneRegions W A' \ hyperplaneRegions H A', 1).trans_le
      (Finset.sum_le_sum fun r' hr' ↦ hfib1 r' (Finset.sdiff_subset hr'))
  have hpart : (hyperplaneRegions H A').card +
      (hyperplaneRegions W A' \ hyperplaneRegions H A').card = (hyperplaneRegions W A').card := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset hReg_H_sub]
  dsimp only [H] at hcard_sum h1 h2 hpart; omega

/-- Inductive flat-to-region inequality: for any linear subspace $W \le \mathbb{R}^\iota$ and any
finite set $A \subseteq \mathbb{R}^\iota$ disjoint from $W^\perp$, $|\mathcal{F}(W, A)| \le
|\mathcal{R}_W(A)|$. -/
theorem card_hyperplaneFlats_le_card_hyperplaneRegions {ι : Type*} [Fintype ι]
    (W : Submodule ℝ (ι → ℝ)) (A : Finset (ι → ℝ))
    (hA : ∀ a ∈ A, ∃ w ∈ W, w ⬝ᵥ a ≠ 0) :
    (hyperplaneFlats W A).card ≤ (hyperplaneRegions W A).card := by
  classical induction A using Finset.induction_on generalizing W with
  | empty =>
    have hset : hyperplaneFlats W ∅ = {W} := by
      ext F; simp only [mem_hyperplaneFlats, Finset.subset_empty, exists_eq_left,
        Finset.coe_empty, Finset.mem_singleton]
      rw [show dotOrtho (∅ : Set (ι → ℝ)) = ⊤ by ext w; simp, inf_top_eq]
    rw [hset, Finset.card_singleton, Nat.succ_le_iff, Finset.card_pos]
    exact ⟨fun a ↦ absurd a.property (Finset.notMem_empty a.val), mem_hyperplaneRegions.mpr
      ⟨0, W.zero_mem, fun a ha ↦ absurd ha (Finset.notMem_empty a),
        fun a ↦ absurd a.property (Finset.notMem_empty a.val)⟩⟩
  | @insert a₀ A' _ ih =>
    have hA' : ∀ a ∈ A', ∃ w ∈ W, w ⬝ᵥ a ≠ 0 := fun a ha ↦ hA a (Finset.mem_insert_of_mem ha)
    have ha₀W : ∃ w ∈ W, w ⬝ᵥ a₀ ≠ 0 := hA a₀ (Finset.mem_insert_self a₀ A')
    let H := W ⊓ dotOrtho ({a₀} : Set (ι → ℝ))
    let res : (↥(insert a₀ A') → Bool) → (↥A' → Bool) :=
      fun r a ↦ r ⟨a.val, Finset.mem_insert_of_mem a.property⟩
    by_cases hcase : ∃ a₁ ∈ A', W ⊓ dotOrtho ({a₁} : Set (ι → ℝ)) = H
    · rcases hcase with ⟨a₁, ha₁, h_eq⟩
      have hReg_sub : hyperplaneRegions W A' ⊆ (hyperplaneRegions W (insert a₀ A')).image res := by
        intro r' hr'; rcases mem_hyperplaneRegions.mp hr' with ⟨w, hwW, hne, heval⟩
        have hne₀ : w ⬝ᵥ a₀ ≠ 0 := fun hw0 ↦ by
          have hwH : w ∈ H := ⟨hwW, fun t ht ↦ by rw [Set.mem_singleton_iff.mp ht]; exact hw0⟩
          rw [← h_eq] at hwH; exact hne a₁ ha₁ (hwH.2 a₁ rfl)
        refine Finset.mem_image.mpr ⟨fun a ↦ decide (0 < w ⬝ᵥ a.val), mem_hyperplaneRegions.mpr
          ⟨w, hwW, fun a ha ↦ (Finset.mem_insert.mp ha).elim (fun h ↦ h ▸ hne₀) (hne a),
            fun _ ↦ rfl⟩, funext fun a ↦ (heval a).symm⟩
      calc (hyperplaneFlats W (insert a₀ A')).card
          = (hyperplaneFlats W A').card := hyperplaneFlats_insert_eq_of_mem_eq W A' ha₁ h_eq ▸ rfl
        _ ≤ (hyperplaneRegions W A').card := ih W hA'
        _ ≤ ((hyperplaneRegions W (insert a₀ A')).image res).card := Finset.card_le_card hReg_sub
        _ ≤ (hyperplaneRegions W (insert a₀ A')).card := Finset.card_image_le
    · have hHA' : ∀ a ∈ A', ∃ h ∈ H, h ⬝ᵥ a ≠ 0 := fun a ha ↦ by
        by_contra hcon; push Not at hcon
        have hle : H ≤ W ⊓ dotOrtho ({a} : Set (ι → ℝ)) :=
          le_inf inf_le_left fun h hh s hs ↦ Set.mem_singleton_iff.mp hs ▸ hcon h hh
        have hdim_H : Module.finrank ℝ ↥H + 1 = Module.finrank ℝ W :=
          finrank_inf_dotOrtho_singleton_add_one ha₀W
        have hdim_a := finrank_inf_dotOrtho_singleton_add_one (hA' a ha)
        exact hcase ⟨a, ha, (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm⟩
      calc (hyperplaneFlats W (insert a₀ A')).card
          ≤ (hyperplaneFlats W A' ∪ hyperplaneFlats H A').card :=
            Finset.card_le_card (hyperplaneFlats_insert_subset W A' a₀)
        _ ≤ (hyperplaneFlats W A').card + (hyperplaneFlats H A').card := Finset.card_union_le _ _
        _ ≤ (hyperplaneRegions W A').card + (hyperplaneRegions H A').card :=
          Nat.add_le_add (ih W hA') (ih H hHA')
        _ ≤ (hyperplaneRegions W (insert a₀ A')).card :=
          hyperplaneRegions_insert_split W A' a₀ ha₀W

/-- For $d \ge 1$, the number of strict sign regions of `BooleanFunction.posSignHalfCube` in
$\mathbb{R}^d$ equals `BooleanFunction.selfDualThresholdCount` $d$. -/
theorem card_hyperplaneRegions_posSignHalfCube {d : ℕ} (hd : 1 ≤ d) :
    (hyperplaneRegions (⊤ : Submodule ℝ (Fin d → ℝ)) (posSignHalfCube d)).card =
      selfDualThresholdCount d := by
  classical
  rw [selfDualThresholdCount_eq_card_filter]
  let decode : (Fin d → ℝ) → (Fin d → Bool) := fun v i ↦ decide (v i = 1)
  have hdecode_sign : ∀ x : Fin d → Bool, decode (boolSignVec x) = x := fun x ↦ funext fun i ↦ by
    dsimp only [decode]; cases hx : x i
    · rw [boolSignVec_apply, hx]; exact decide_eq_false (by norm_num)
    · rw [boolSignVec_apply, hx]; simp
  have hpos_half : ∀ x : Fin d → Bool,
      boolSignVec x ∈ posSignHalfCube d ∨ boolSignVec (boolAntipode x) ∈ posSignHalfCube d := by
    intro x; cases hx0 : x ⟨0, hd⟩
    · exact Or.inr (mem_posSignHalfCube.mpr ⟨⟨hd,
        by rw [boolSignVec_apply, boolAntipode_apply, hx0]; simp⟩, boolAntipode x, rfl⟩)
    · exact Or.inl (mem_posSignHalfCube.mpr ⟨⟨hd, by rw [boolSignVec_apply, hx0]; simp⟩, x, rfl⟩)
  refine (Finset.card_bij (fun f _ v ↦ f (decode v.val)) ?_ ?_ ?_).symm
  · intro f hf
    rcases isSelfDualBool_and_isLinearThreshold_iff.mp (Finset.mem_filter.mp hf).2 with
      ⟨_, w, hw_ne, hw_iff⟩
    refine mem_hyperplaneRegions.mpr ⟨w, Submodule.mem_top,
      fun v hv ↦ by rcases (mem_posSignHalfCube.mp hv).2 with ⟨x, rfl⟩; exact hw_ne x,
      fun v ↦ by rcases (mem_posSignHalfCube.mp v.property).2 with ⟨x, hx⟩
                 rw [← hx, hdecode_sign x, Bool.eq_iff_iff, decide_eq_true_eq]; exact hw_iff x⟩
  · intro f hf g hg hfg
    have hf_sd := (Finset.mem_filter.mp hf).2.1; have hg_sd := (Finset.mem_filter.mp hg).2.1
    ext x; rcases hpos_half x with hx_pos | hx_anti
    · simpa only [hdecode_sign] using congr_fun hfg ⟨boolSignVec x, hx_pos⟩
    · have h1 := congr_fun hfg ⟨boolSignVec (boolAntipode x), hx_anti⟩
      simp only [hdecode_sign, isSelfDualBool_iff.mp hf_sd x, isSelfDualBool_iff.mp hg_sd x] at h1
      exact Bool.not_inj h1
  · intro r hr; rcases mem_hyperplaneRegions.mp hr with ⟨w, _, hw_ne, heval⟩
    let f : (Fin d → Bool) → Bool := fun x ↦ decide (0 < w ⬝ᵥ boolSignVec x)
    have hf_ne : ∀ x : Fin d → Bool, w ⬝ᵥ boolSignVec x ≠ 0 := fun x ↦
      (hpos_half x).elim (hw_ne _) fun hx ↦ by
        rw [← neg_ne_zero, ← dotProduct_neg, ← boolSignVec_boolAntipode]; exact hw_ne _ hx
    refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f,
      isSelfDualBool_and_isLinearThreshold_iff.mpr ⟨⟨⟨0, hd⟩⟩, w, hf_ne, fun x ↦ by simp [f]⟩⟩,
      funext fun v ↦ ?_⟩
    rcases (mem_posSignHalfCube.mp v.property).2 with ⟨x, hx⟩; rw [← hx, hdecode_sign x, heval v,
      ← hx]

/-- For $d \ge 1$, any finite family $\mathcal{U}$ of subspaces $U \le \mathbb{R}^d$ satisfying
$U = \mathrm{span}_{\mathbb{R}}(U \cap Q_+^d)$ has cardinality at most
`BooleanFunction.selfDualThresholdCount` $d$. -/
theorem card_subspaces_spanned_by_posSignHalfCube_le {d : ℕ} (hd : 1 ≤ d)
    (𝒰 : Finset (Submodule ℝ (Fin d → ℝ)))
    (h𝒰 : ∀ U ∈ 𝒰, U = Submodule.span ℝ {v : Fin d → ℝ | v ∈ posSignHalfCube d ∧ v ∈ U}) :
    𝒰.card ≤ selfDualThresholdCount d := by
  classical
  have hinj : Set.InjOn (fun U : Submodule ℝ (Fin d → ℝ) ↦ dotOrtho (U : Set (Fin d → ℝ)))
      (𝒰 : Set (Submodule ℝ (Fin d → ℝ))) := fun U _ V _ hUV ↦ by
    have := congr_arg (fun W : Submodule ℝ (Fin d → ℝ) ↦ dotOrtho (W : Set (Fin d → ℝ))) hUV
    simpa only [dotOrtho_dotOrtho] using this
  have hsub : 𝒰.image (fun U : Submodule ℝ (Fin d → ℝ) ↦ dotOrtho (U : Set (Fin d → ℝ))) ⊆
      hyperplaneFlats (⊤ : Submodule ℝ (Fin d → ℝ)) (posSignHalfCube d) := by
    intro W hW; rcases Finset.mem_image.mp hW with ⟨U, hU, rfl⟩
    refine mem_hyperplaneFlats.mpr
      ⟨(posSignHalfCube d).filter (· ∈ U), Finset.filter_subset _ _, ?_⟩
    rw [top_inf_eq]; ext w; simp only [mem_dotOrtho, SetLike.mem_coe, Finset.mem_filter]
    refine ⟨fun hw s hs ↦ hw s hs.2, fun hw s hs ↦ ?_⟩
    have hle : Submodule.span ℝ {v : Fin d → ℝ | v ∈ posSignHalfCube d ∧ v ∈ U} ≤ dotOrtho {w} := by
      rw [Submodule.span_le]; intro v hv; rw [SetLike.mem_coe, mem_dotOrtho]
      intro w' hw'; rw [Set.mem_singleton_iff.mp hw', dotProduct_comm]; exact hw v hv
    have hs_mem := hle (h𝒰 U hU ▸ hs); rw [mem_dotOrtho] at hs_mem
    rw [dotProduct_comm]; exact hs_mem w rfl
  have hdisj : ∀ v ∈ posSignHalfCube d, ∃ w ∈ (⊤ : Submodule ℝ (Fin d → ℝ)), w ⬝ᵥ v ≠ 0 := by
    intro v hv; rcases (mem_posSignHalfCube.mp hv).1 with ⟨_, hv0⟩
    refine ⟨Pi.single ⟨0, hd⟩ 1, Submodule.mem_top, ?_⟩
    rw [show (Pi.single ⟨0, hd⟩ (1 : ℝ)) ⬝ᵥ v = v ⟨0, hd⟩ from by
      rw [dotProduct, Finset.sum_eq_single ⟨0, hd⟩]
      · simp
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ _) h, hv0]; exact one_ne_zero
  calc 𝒰.card = (𝒰.image fun U : Submodule ℝ (Fin d → ℝ) ↦
        dotOrtho (U : Set (Fin d → ℝ))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (hyperplaneFlats ⊤ (posSignHalfCube d)).card := Finset.card_le_card hsub
    _ ≤ (hyperplaneRegions ⊤ (posSignHalfCube d)).card :=
        card_hyperplaneFlats_le_card_hyperplaneRegions _ _ hdisj
    _ = selfDualThresholdCount d := card_hyperplaneRegions_posSignHalfCube hd

end HyperplaneRegions

end BooleanFunction
