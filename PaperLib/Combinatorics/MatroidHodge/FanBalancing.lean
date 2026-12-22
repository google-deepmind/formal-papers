module

public import PaperLib.Combinatorics.MatroidHodge.SimplicialFan

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Expand
import TauCeti.RingTheory.MvPolynomial.Homogeneous.LinearForm
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.Homogeneous.ProjectiveNullstellensatz
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Saturation

/-!
# Balancing, Normalized Degree Maps, Base Fans, and Ample/Nef Cones

Develops balanced simplicial fans (`IsBalanced`) and proves the universal existence, uniqueness,
star compatibility, and isomorphism invariance of the normalized top-degree functional
`balancedDeg : S.piece S.dim →ₗ[ℝ] ℝ`. Constructs the base fans `pointFan` and `projLineFan`
and introduces the non-recursive nef and ample cones (`IsNef`, `IsAmple`) with their star
restriction and isomorphism properties.

## Main declarations

- `SimplicialFan.IsBalanced`, `SimplicialFan.IsBalanced.star`, `SimplicialFan.IsBalanced.fanIso`.
- `SimplicialFan.balancedDeg`, `SimplicialFan.balancedDeg_coneMonomial`,
  `SimplicialFan.balancedDeg_rayClass_mul`, `SimplicialFan.balancedDeg_eq_of_coneMonomial`,
  `SimplicialFan.balancedDeg_fanIso`.
- `SimplicialFan.pointFan`, `SimplicialFan.isBalanced_pointFan`,
  `SimplicialFan.projLineFan`, `SimplicialFan.isBalanced_projLineFan`.
- `SimplicialFan.IsNef`, `SimplicialFan.IsAmple`, `SimplicialFan.IsNef.starPull`,
  `SimplicialFan.IsAmple.starPull`.
-/

@[expose] public section

namespace SimplicialFan

/-! ### 1. Balancing and Universal Normalized Degree Map -/

section Balancing
variable {V : Type} [Fintype V] [DecidableEq V]

lemma insert_starLift_insert (S : SimplicialFan V) (v : V) (w : S.StarVert v)
    (τ : Finset (S.StarVert v)) :
    insert w.val (insert v (S.starLift v τ)) = insert v (S.starLift v (insert w τ)) := by
  ext x
  simp only [Finset.mem_insert, mem_starLift_iff]
  constructor
  · rintro (rfl | rfl | ⟨u, hu, rfl⟩)
    · exact Or.inr ⟨w, Or.inl rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨u, Or.inr hu, rfl⟩
  · rintro (rfl | ⟨u, (rfl | hu), rfl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨u, hu, rfl⟩)

/-- A simplicial fan `S` is **balanced** (with constant weight `1`) if around every codimension-`1`
cone `τ`, every linear form vanishing on `τ` sums to `0` over the rays of `star(τ)`. -/
def IsBalanced (S : SimplicialFan V) : Prop :=
  ∀ τ ∈ S.cones, τ.card + 1 = S.dim →
    ∀ f ∈ S.linForms, (∀ u ∈ τ, f u = 0) →
      ∑ w ∈ Finset.univ.filter (fun w ↦ w ∉ τ ∧ insert w τ ∈ S.cones), f w = 0

lemma IsBalanced.star {S : SimplicialFan V} (hbal : S.IsBalanced) (v : V) :
    (S.star v).IsBalanced := by
  intro τ hτ hcard g hg hgz
  obtain ⟨f, hf, hfv, hgf⟩ := hg
  have hτ_mem : insert v (S.starLift v τ) ∈ S.cones := (S.mem_star_cones_iff v).mp hτ
  have hdim_pos : 1 ≤ S.dim := by
    have := S.card_le_dim (S.singleton_mem v); simpa using this
  have hcard' : (insert v (S.starLift v τ)).card + 1 = S.dim := by
    rw [Finset.card_insert_of_notMem (S.notMem_starLift v τ), S.card_starLift]
    rw [S.star_dim] at hcard; omega
  have hzero : ∀ u ∈ insert v (S.starLift v τ), f u = 0 := by
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact hfv
    · obtain ⟨w, hwτ, rfl⟩ := (S.mem_starLift_iff v τ u).mp hu'
      rw [← hgf w]; exact hgz w hwτ
  have hbal_eq := hbal _ hτ_mem hcard' f hf hzero
  rw [← hbal_eq]
  refine Finset.sum_nbij Subtype.val ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_ (fun w _ ↦ hgf w)
  · intro w hw
    obtain ⟨hw_not, hw_ins⟩ := (Finset.mem_filter.mp hw).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ w.val, ?_, ?_⟩
    · intro hmem
      rcases Finset.mem_insert.mp hmem with h1 | h2
      · exact w.property.1 h1
      · obtain ⟨u, huτ, hEq⟩ := Finset.mem_map.mp h2
        exact hw_not (Subtype.ext hEq ▸ huτ)
    · rw [S.insert_starLift_insert v w τ]
      exact (S.mem_star_cones_iff v).mp hw_ins
  · intro x hx
    obtain ⟨hx_not, hx_ins⟩ := (Finset.mem_filter.mp hx).2
    have hxv : x ≠ v := fun h ↦ by rw [h] at hx_not; exact hx_not (Finset.mem_insert_self v _)
    have hpair : ({v, x} : Finset V) ∈ S.cones := S.down_closed hx_ins fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with hzv | hz'
      · rw [hzv]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self v _)
      · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_insert_self x _
    let w : S.StarVert v := ⟨x, hxv, hpair⟩
    refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_, ?_⟩, rfl⟩
    · intro hwτ
      exact hx_not (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨w, hwτ, rfl⟩))
    · rw [mem_star_cones_iff, ← S.insert_starLift_insert v w τ]
      exact hx_ins

lemma IsBalanced.fanIso {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] {S₁ : SimplicialFan V₁} {S₂ : SimplicialFan V₂}
    (e : FanIso S₁ S₂) (hbal : S₁.IsBalanced) : S₂.IsBalanced := by
  intro τ hτ hcard f hf hfz
  let τ₁ : Finset V₁ := τ.map e.toEquiv.symm.toEmbedding
  have hτ₁ : τ₁ ∈ S₁.cones := (e.symm.cones_iff τ).mp hτ
  have hcard₁ : τ₁.card + 1 = S₁.dim := by rw [Finset.card_map, e.dim_eq]; exact hcard
  have hf₁ : f ∘ e.toEquiv ∈ S₁.linForms := (e.linForms_iff f).mp hf
  have hfz₁ : ∀ u ∈ τ₁, (f ∘ e.toEquiv) u = 0 := fun u hu ↦ by
    obtain ⟨w, hwτ, rfl⟩ := Finset.mem_map.mp hu
    simpa [Function.comp_def] using hfz w hwτ
  have hbal₁ := hbal τ₁ hτ₁ hcard₁ _ hf₁ hfz₁
  rw [← hbal₁]
  refine Finset.sum_nbij e.toEquiv.symm ?_ (fun _ _ _ _ h ↦ e.toEquiv.symm.injective h) ?_
    (fun w _ ↦ by simp)
  · intro w hw
    obtain ⟨hw_not, hw_ins⟩ := (Finset.mem_filter.mp hw).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro hm; obtain ⟨x, hxτ, hEq⟩ := Finset.mem_map.mp hm
      exact hw_not (e.toEquiv.symm.injective hEq ▸ hxτ)
    · have h := (e.symm.cones_iff (insert w τ)).mp hw_ins
      simpa [τ₁, Finset.map_insert] using h
  · intro u hu
    obtain ⟨hu_not, hu_ins⟩ := (Finset.mem_filter.mp hu).2
    refine ⟨e.toEquiv u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, by simp⟩
    · intro hm; exact hu_not (Finset.mem_map.mpr ⟨e.toEquiv u, hm, by simp⟩)
    · have h := (e.cones_iff (insert u τ₁)).mp hu_ins
      have hmap : τ₁.map e.toEquiv.toEmbedding = τ := by ext x; simp [τ₁]
      simpa [Finset.map_insert, hmap] using h

/-- Uniqueness of linear functionals on `S.piece S.dim` determined on maximal cones. -/
lemma linearMap_piece_dim_eq_of_coneMonomial (S : SimplicialFan V)
    {φ ψ : S.piece S.dim →ₗ[ℝ] ℝ}
    (h : ∀ σ ∈ S.cones, ∀ hc : σ.card = S.dim,
      φ ⟨S.coneMonomial σ, hc ▸ S.coneMonomial_mem_piece σ⟩ =
        ψ ⟨S.coneMonomial σ, hc ▸ S.coneMonomial_mem_piece σ⟩) :
    φ = ψ := by
  ext ⟨x, hx⟩
  have hmem := S.piece_eq_span_coneMonomial S.dim ▸ hx
  refine Submodule.span_induction (p := fun y hy ↦
      φ ⟨y, (S.piece_eq_span_coneMonomial S.dim).symm ▸ hy⟩ =
        ψ ⟨y, (S.piece_eq_span_coneMonomial S.dim).symm ▸ hy⟩)
    (fun _ ⟨σ, hσ, hc, hEq⟩ ↦ by subst hEq; exact h σ hσ hc)
    (by
      change φ 0 = ψ 0
      rw [map_zero, map_zero])
    (fun a b ha hb iha ihb ↦ by
      have ha' : a ∈ S.piece S.dim := (S.piece_eq_span_coneMonomial S.dim).symm ▸ ha
      have hb' : b ∈ S.piece S.dim := (S.piece_eq_span_coneMonomial S.dim).symm ▸ hb
      change φ (⟨a, ha'⟩ + ⟨b, hb'⟩) = ψ (⟨a, ha'⟩ + ⟨b, hb'⟩)
      rw [map_add, map_add, iha, ihb])
    (fun c a ha iha ↦ by
      have ha' : a ∈ S.piece S.dim := (S.piece_eq_span_coneMonomial S.dim).symm ▸ ha
      change φ (c • ⟨a, ha'⟩) = ψ (c • ⟨a, ha'⟩)
      rw [map_smul, map_smul, iha])
    hmem

private lemma homogeneousComponent_zero_eq_zero_of_mem_chowIdeal (S : SimplicialFan V)
    {b : MvPolynomial V ℝ} (hb : b ∈ S.chowIdeal) :
    MvPolynomial.homogeneousComponent 0 b = 0 := by
  rw [MvPolynomial.homogeneousComponent_zero, ← MvPolynomial.constantCoeff_eq,
    S.constantCoeff_eq_zero_of_mem_chowIdeal hb, map_zero]

private lemma finsupp_degree_add' {V : Type} (a b : V →₀ ℕ) :
    (a + b).degree = a.degree + b.degree := by
  rw [Finsupp.degree_eq_weight_one, map_add]

private lemma exists_descendPiece (S : SimplicialFan V) (φ : MvPolynomial V ℝ →ₗ[ℝ] ℝ)
    (hvan : ∀ p : MvPolynomial V ℝ, p.IsHomogeneous S.dim → p ∈ S.chowIdeal → φ p = 0)
    (x : S.piece S.dim) :
    ∃ r : ℝ, ∀ p : MvPolynomial V ℝ, p.IsHomogeneous S.dim →
      Ideal.Quotient.mk S.chowIdeal p = x.val → φ p = r := by
  obtain ⟨p₀, hp₀, hmk₀⟩ := S.mem_piece_iff.mp x.property
  refine ⟨φ p₀, fun p hp hmk ↦ ?_⟩
  have h0 := hvan (p - p₀) (hp.sub hp₀) (Ideal.Quotient.eq.mp (hmk.trans hmk₀.symm))
  rwa [map_sub, sub_eq_zero] at h0

private noncomputable def descendPieceFunctional (S : SimplicialFan V)
    (φ : MvPolynomial V ℝ →ₗ[ℝ] ℝ)
    (hvan : ∀ p : MvPolynomial V ℝ, p.IsHomogeneous S.dim → p ∈ S.chowIdeal → φ p = 0) :
    S.piece S.dim →ₗ[ℝ] ℝ where
  toFun x := (exists_descendPiece S φ hvan x).choose
  map_add' x y := by
    obtain ⟨px, hpx, hmx⟩ := S.mem_piece_iff.mp x.property
    obtain ⟨py, hpy, hmy⟩ := S.mem_piece_iff.mp y.property
    have hx := (exists_descendPiece S φ hvan x).choose_spec px hpx hmx
    have hy := (exists_descendPiece S φ hvan y).choose_spec py hpy hmy
    have hxy := (exists_descendPiece S φ hvan (x + y)).choose_spec (px + py) (hpx.add hpy)
      (by rw [map_add, hmx, hmy]; rfl)
    rw [← hx, ← hy, ← hxy, map_add]
  map_smul' c x := by
    obtain ⟨px, hpx, hmx⟩ := S.mem_piece_iff.mp x.property
    have hx := (exists_descendPiece S φ hvan x).choose_spec px hpx hmx
    have hcx := (exists_descendPiece S φ hvan (c • x)).choose_spec (MvPolynomial.C c * px)
      (by simpa only [zero_add] using (MvPolynomial.isHomogeneous_C V c).mul hpx)
      (by rw [S.mk_C_mul, hmx]; rfl)
    have hsm : MvPolynomial.C c * px = c • px := by
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq]
    rw [hsm, map_smul] at hcx
    rw [← hx, ← hcx]; rfl

private lemma descendPieceFunctional_apply (S : SimplicialFan V)
    (φ : MvPolynomial V ℝ →ₗ[ℝ] ℝ)
    (hvan : ∀ p : MvPolynomial V ℝ, p.IsHomogeneous S.dim → p ∈ S.chowIdeal → φ p = 0)
    (p : MvPolynomial V ℝ) (hp : p.IsHomogeneous S.dim) :
    descendPieceFunctional S φ hvan
      ⟨Ideal.Quotient.mk S.chowIdeal p, S.mem_piece_iff.mpr ⟨p, hp, rfl⟩⟩ =
      φ p :=
  ((exists_descendPiece S φ hvan _).choose_spec p hp rfl).symm

/-- Inductive existence of the normalized balanced degree map with star compatibility. -/
theorem exists_balancedDeg_aux :
    ∀ (d : ℕ) {V : Type} [Fintype V] [DecidableEq V] (S : SimplicialFan V),
      S.dim = d → S.IsBalanced →
      ∃ deg : S.piece S.dim →ₗ[ℝ] ℝ,
        (∀ σ ∈ S.cones, ∀ hc : σ.card = S.dim,
          deg ⟨S.coneMonomial σ, hc ▸ S.coneMonomial_mem_piece σ⟩ = 1) ∧
        (∀ (v : V) (deg_v : (S.star v).piece (S.star v).dim →ₗ[ℝ] ℝ),
          (∀ τ ∈ (S.star v).cones, ∀ hτ : τ.card = (S.star v).dim,
            deg_v ⟨(S.star v).coneMonomial τ,
              hτ ▸ (S.star v).coneMonomial_mem_piece τ⟩ = 1) →
          ∀ y : S.piece (S.dim - 1),
            deg ⟨S.rayClass v * y.val, by
                have hpos : 1 ≤ S.dim := by simpa using S.card_le_dim (S.singleton_mem v)
                have hm := SetLike.GradedMul.mul_mem (S.rayClass_mem_one v) y.property
                rwa [Nat.add_sub_of_le hpos] at hm⟩ =
              deg_v ⟨S.starPull v y.val, S.starPull_mem_piece v y.property⟩) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro V _ _ S hd hbal
    rcases d with _ | d'
    · -- d = 0
      have hEmpty : IsEmpty V := S.isEmpty_of_dim_eq_zero hd
      let eval0 : S.ChowRing →ₐ[ℝ] ℝ :=
        Ideal.Quotient.liftₐ S.chowIdeal (MvPolynomial.aeval fun _ : V ↦ (0 : ℝ))
          fun p hp ↦ by
            simpa [MvPolynomial.aeval_def, MvPolynomial.constantCoeff_eq] using
              S.constantCoeff_eq_zero_of_mem_chowIdeal hp
      refine ⟨eval0.toLinearMap.comp (S.piece S.dim).subtype, fun σ _ hcard ↦ ?_,
        fun v ↦ hEmpty.elim v⟩
      have hσ0 : σ = ∅ := Finset.card_eq_zero.mp (hcard.trans hd)
      subst hσ0; simp [eval0]
    · rcases d' with _ | d''
      · -- d = 1
        let linSum : MvPolynomial V ℝ →ₗ[ℝ] ℝ :=
          { toFun := fun p : MvPolynomial V ℝ ↦ ∑ v : V, p.coeff (Finsupp.single v 1)
            map_add' := fun p q ↦ by
              simp only [AddMonoidAlgebra.coeff_add, add_apply, Finset.sum_add_distrib]
            map_smul' := fun c p ↦ by
              simp only [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul,
                Finset.mul_sum, RingHom.id_apply] }
        have hvan : ∀ p : MvPolynomial V ℝ, p.IsHomogeneous 1 → p ∈ S.chowIdeal →
            linSum p = 0 := by
          intro p hp hmem
          obtain ⟨u, hu, q, hq, rfl⟩ := Submodule.mem_sup.mp hmem
          have h1 : linSum (u + q) =
              linSum (MvPolynomial.homogeneousComponent 1 u) +
                linSum (MvPolynomial.homogeneousComponent 1 q) := by
            rw [← map_add, ← map_add, MvPolynomial.homogeneousComponent_eq_self hp]
          rw [h1]
          have hu1 : MvPolynomial.homogeneousComponent 1 u = 0 := by
            refine Submodule.span_induction (fun _ ⟨τ, hτ, hEq⟩ ↦ ?_) (by simp)
              (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
              (fun a b hb_mem hb ↦ ?_) hu
            · have hcard : 2 ≤ τ.card := by
                by_contra hlt
                push Not at hlt
                have h01 : τ.card = 0 ∨ τ.card = 1 := by omega
                rcases h01 with h0 | h1'
                · exact hτ (Finset.card_eq_zero.mp h0 ▸ S.empty_mem)
                · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1'; exact hτ (S.singleton_mem v)
              have hhom : (∏ v ∈ τ, (MvPolynomial.X v : MvPolynomial V ℝ)).IsHomogeneous
                  τ.card := by
                simpa using MvPolynomial.IsHomogeneous.prod τ _ (fun _ ↦ 1)
                  fun v _ ↦ MvPolynomial.isHomogeneous_X ℝ v
              rw [hEq, MvPolynomial.homogeneousComponent_of_mem hhom]
              simp [show (1 : ℕ) ≠ τ.card by omega]
            · have hant : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
              rw [smul_eq_mul, MvPolynomial.homogeneousComponent_mul, hant,
                Finset.sum_pair (by decide), hb, mul_zero, zero_add,
                S.homogeneousComponent_zero_eq_zero_of_mem_chowIdeal (Ideal.mem_sup_left hb_mem),
                mul_zero]
          have hq1 : linSum (MvPolynomial.homogeneousComponent 1 q) = 0 := by
            refine Submodule.span_induction (fun _ ⟨f, hf, hEq⟩ ↦ ?_) (by simp)
              (fun _ _ _ _ ha hb ↦ by rw [map_add, map_add, ha, hb, add_zero])
              (fun a b hb_mem hb ↦ ?_) hq
            · rw [hEq, MvPolynomial.homogeneousComponent_eq_self (isHomogeneous_linFormPoly f)]
              have hval : linSum (linFormPoly f) = ∑ v : V, f v := by
                change ∑ v : V, (linFormPoly f).coeff (Finsupp.single v 1) = ∑ v : V, f v
                refine Finset.sum_congr rfl fun v _ ↦ ?_
                rw [linFormPoly_def, MvPolynomial.coeff_sum, Finset.sum_eq_single v]
                · simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
                · intro w _ hne
                  have hsing : Finsupp.single w (1 : ℕ) ≠ Finsupp.single v 1 := fun h ↦
                    hne (by
                      have := congrArg (fun g : V →₀ ℕ ↦ g w) h
                      simp [Finsupp.single_eq_of_ne hne] at this)
                  simp [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X, hsing.symm]
                · intro h; exact absurd (Finset.mem_univ v) h
              rw [hval]
              have hbal0 := hbal ∅ S.empty_mem (by simp [hd]) f hf (by simp)
              simpa [S.singleton_mem] using hbal0
            · have hant : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
              rw [smul_eq_mul, MvPolynomial.homogeneousComponent_mul, hant,
                Finset.sum_pair (by decide),
                S.homogeneousComponent_zero_eq_zero_of_mem_chowIdeal (Ideal.mem_sup_right hb_mem),
                mul_zero, add_zero, MvPolynomial.homogeneousComponent_zero,
                ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, map_smul, hb, smul_zero]
          rw [hu1, map_zero, zero_add, hq1]
        have hd1 : S.dim = 1 := hd
        have hvan' : ∀ p : MvPolynomial V ℝ, p.IsHomogeneous S.dim → p ∈ S.chowIdeal →
            linSum p = 0 := fun p hp ↦ hvan p (by rwa [← hd1])
        let deg := descendPieceFunctional S linSum hvan'
        have hdeg_ray :
            ∀ v : V, deg ⟨S.rayClass v, hd1.symm ▸ S.rayClass_mem_one v⟩ = 1 := by
          intro v
          have h1 := descendPieceFunctional_apply S linSum hvan'
            (MvPolynomial.X v) (hd1.symm ▸ MvPolynomial.isHomogeneous_X ℝ v)
          refine h1.trans ?_
          change ∑ w : V, (MvPolynomial.X v : MvPolynomial V ℝ).coeff (Finsupp.single w 1) = 1
          rw [Finset.sum_eq_single v]
          · simp [MvPolynomial.coeff_X]
          · intro w _ hne
            have hsing : Finsupp.single v (1 : ℕ) ≠ Finsupp.single w 1 := fun h ↦
              hne (by
                have := congrArg (fun g : V →₀ ℕ ↦ g w) h
                simp [Finsupp.single_eq_of_ne hne] at this)
            simp [MvPolynomial.coeff_X, hsing.symm]
          · intro h; exact absurd (Finset.mem_univ v) h
        refine ⟨deg, fun σ _ hcard ↦ ?_, fun v deg_v hdeg_v y ↦ ?_⟩
        · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (hcard.trans hd1)
          simpa using hdeg_ray v
        · have hy0 : y.val ∈ S.piece 0 := by simpa [hd1] using y.property
          rw [S.piece_zero_eq_span_one] at hy0
          obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hy0
          have hL : (⟨S.rayClass v * y.val, by
              have hpos : 1 ≤ S.dim := by omega
              have hm := SetLike.GradedMul.mul_mem (S.rayClass_mem_one v) y.property
              rwa [Nat.add_sub_of_le hpos] at hm⟩ : S.piece S.dim) =
              r • ⟨S.rayClass v, hd1.symm ▸ S.rayClass_mem_one v⟩ := by
            ext; simp [← hr, mul_one]
          have hR : (⟨S.starPull v y.val, S.starPull_mem_piece v y.property⟩ :
              (S.star v).piece (S.star v).dim) =
              r • ⟨(S.star v).coneMonomial ∅, by
                have hc : (∅ : Finset (S.StarVert v)).card = (S.star v).dim := by
                  simp [hd1]
                exact hc ▸ (S.star v).coneMonomial_mem_piece ∅⟩ := by
            ext; simp [← hr, map_smul]; rfl
          rw [hL, hR, map_smul, map_smul, hdeg_ray v,
            hdeg_v ∅ (S.star v).empty_mem (by simp [hd1])]
      · -- d = d'' + 2
        have hd2 : S.dim = d'' + 2 := hd
        have hstar_ex : ∀ v : V, ∃ deg_v : (S.star v).piece (S.star v).dim →ₗ[ℝ] ℝ,
            (∀ τ ∈ (S.star v).cones, ∀ hc : τ.card = (S.star v).dim,
              deg_v ⟨(S.star v).coneMonomial τ,
                hc ▸ (S.star v).coneMonomial_mem_piece τ⟩ = 1) ∧
            (∀ (u' : S.StarVert v)
                (deg_u : ((S.star v).star u').piece ((S.star v).star u').dim →ₗ[ℝ] ℝ),
              (∀ τ ∈ ((S.star v).star u').cones, ∀ hc : τ.card = ((S.star v).star u').dim,
                deg_u ⟨((S.star v).star u').coneMonomial τ,
                  hc ▸ ((S.star v).star u').coneMonomial_mem_piece τ⟩ = 1) →
              ∀ z : (S.star v).piece ((S.star v).dim - 1),
                deg_v ⟨(S.star v).rayClass u' * z.val, by
                    have hpos : 1 ≤ (S.star v).dim := by simp [hd2]
                    have hm := SetLike.GradedMul.mul_mem ((S.star v).rayClass_mem_one u') z.property
                    rwa [Nat.add_sub_of_le hpos] at hm⟩ =
                  deg_u ⟨(S.star v).starPull u' z.val,
                      (S.star v).starPull_mem_piece u' z.property⟩) :=
          fun v ↦ ih (d'' + 1) (by omega) (S.star v) (by simp [hd2]) (hbal.star v)
        let degStar (v : V) : (S.star v).piece (d'' + 1) →ₗ[ℝ] ℝ :=
          (hstar_ex v).choose.comp (LinearEquiv.ofEq _ _
            (congrArg (S.star v).piece (by simp [hd2]))).toLinearMap
        have hdegStar_cone : ∀ (v : V) (τ : Finset (S.StarVert v)),
            τ ∈ (S.star v).cones → ∀ hc : τ.card = d'' + 1,
            degStar v ⟨(S.star v).coneMonomial τ,
              hc ▸ (S.star v).coneMonomial_mem_piece τ⟩ = 1 := by
          intro v τ hτ hc
          have hc' : τ.card = (S.star v).dim := by simp [hd2, hc]
          exact (congrArg (hstar_ex v).choose (Subtype.ext rfl)).trans
            ((hstar_ex v).choose_spec.1 τ hτ hc')
        have hswap : ∀ (u v : V) (y : S.piece d''),
            degStar v ⟨S.starPull v (S.rayClass u * y.val),
              S.starPull_mem_piece v (by simpa [add_comm] using
                SetLike.GradedMul.mul_mem (S.rayClass_mem_one u) y.property)⟩ =
            degStar u ⟨S.starPull u (S.rayClass v * y.val),
              S.starPull_mem_piece u (by simpa [add_comm] using
                SetLike.GradedMul.mul_mem (S.rayClass_mem_one v) y.property)⟩ := by
          intro u v y
          by_cases huv_eq : u = v
          · subst huv_eq; rfl
          · by_cases huv : ({u, v} : Finset V) ∈ S.cones
            · let u' : S.StarVert v := ⟨u, huv_eq, by rwa [Finset.pair_comm]⟩
              let v' : S.StarVert u := ⟨v, Ne.symm huv_eq, huv⟩
              let e := S.doubleStarIso huv huv_eq
              obtain ⟨deg_uv, hdeg_uv, _⟩ := ih d'' (by omega) ((S.star u).star v')
                (by simp [hd2]) ((hbal.star u).star v')
              let castEq := LinearEquiv.ofEq _ _ (congrArg ((S.star u).star v').piece e.dim_eq)
              let deg_vu : ((S.star v).star u').piece ((S.star v).star u').dim →ₗ[ℝ] ℝ :=
                deg_uv.comp (castEq.toLinearMap.comp
                  (e.pieceEquiv ((S.star v).star u').dim).toLinearMap)
              have hdeg_vu : ∀ τ ∈ ((S.star v).star u').cones,
                  ∀ hc : τ.card = ((S.star v).star u').dim,
                  deg_vu ⟨((S.star v).star u').coneMonomial τ,
                    hc ▸ ((S.star v).star u').coneMonomial_mem_piece τ⟩ = 1 := by
                intro τ hτ hc
                have hτ' : τ.map e.toEquiv.toEmbedding ∈ ((S.star u).star v').cones :=
                  (e.cones_iff τ).mp hτ
                have hc' : (τ.map e.toEquiv.toEmbedding).card = ((S.star u).star v').dim := by
                  rw [Finset.card_map, ← e.dim_eq]; exact hc
                have hEq : castEq ((e.pieceEquiv ((S.star v).star u').dim)
                      ⟨((S.star v).star u').coneMonomial τ,
                        hc ▸ ((S.star v).star u').coneMonomial_mem_piece τ⟩) =
                    ⟨((S.star u).star v').coneMonomial (τ.map e.toEquiv.toEmbedding),
                      hc' ▸ ((S.star u).star v').coneMonomial_mem_piece _⟩ := by
                  ext; exact e.chowEquiv_coneMonomial τ
                exact (congrArg deg_uv hEq).trans (hdeg_uv _ hτ' hc')
              have hL_eq : degStar v ⟨S.starPull v (S.rayClass u * y.val),
                    S.starPull_mem_piece v (by simpa [add_comm] using
                      SetLike.GradedMul.mul_mem (S.rayClass_mem_one u) y.property)⟩ =
                  deg_vu ⟨(S.star v).starPull u' (S.starPull v y.val),
                    (S.star v).starPull_mem_piece u' (by
                      have hdim : ((S.star v).star u').dim = d'' := by simp [hd2]
                      exact hdim.symm ▸ S.starPull_mem_piece v y.property)⟩ := by
                have h1 := (hstar_ex v).choose_spec.2 u' deg_vu hdeg_vu
                  ⟨S.starPull v y.val, by
                    have hdim : (S.star v).dim - 1 = d'' := by simp [hd2]
                    exact hdim.symm ▸ S.starPull_mem_piece v y.property⟩
                refine (congrArg (hstar_ex v).choose ?_).trans h1
                ext
                change S.starPull v (S.rayClass u'.val * y.val) =
                  (S.star v).rayClass u' * S.starPull v y.val
                rw [map_mul, S.starPull_rayClass_of_mem v u']
              have hR_eq : degStar u ⟨S.starPull u (S.rayClass v * y.val),
                    S.starPull_mem_piece u (by simpa [add_comm] using
                      SetLike.GradedMul.mul_mem (S.rayClass_mem_one v) y.property)⟩ =
                  deg_uv ⟨(S.star u).starPull v' (S.starPull u y.val),
                    (S.star u).starPull_mem_piece v' (by
                      have hdim : ((S.star u).star v').dim = d'' := by simp [hd2]
                      exact hdim.symm ▸ S.starPull_mem_piece u y.property)⟩ := by
                have h1 := (hstar_ex u).choose_spec.2 v' deg_uv hdeg_uv
                  ⟨S.starPull u y.val, by
                    have hdim : (S.star u).dim - 1 = d'' := by simp [hd2]
                    exact hdim.symm ▸ S.starPull_mem_piece u y.property⟩
                refine (congrArg (hstar_ex u).choose ?_).trans h1
                ext
                change S.starPull u (S.rayClass v'.val * y.val) =
                  (S.star u).rayClass v' * S.starPull u y.val
                rw [map_mul, S.starPull_rayClass_of_mem u v']
              have hMid : deg_vu ⟨(S.star v).starPull u' (S.starPull v y.val),
                    (S.star v).starPull_mem_piece u' (by
                      have hdim : ((S.star v).star u').dim = d'' := by simp [hd2]
                      exact hdim.symm ▸ S.starPull_mem_piece v y.property)⟩ =
                  deg_uv ⟨(S.star u).starPull v' (S.starPull u y.val),
                    (S.star u).starPull_mem_piece v' (by
                      have hdim : ((S.star u).star v').dim = d'' := by simp [hd2]
                      exact hdim.symm ▸ S.starPull_mem_piece u y.property)⟩ := by
                refine congrArg deg_uv ?_
                ext; exact S.doubleStarIso_chowEquiv_starPull huv huv_eq y.val
              exact hL_eq.trans (hMid.trans hR_eq.symm)
            · have h1 : S.starPull v (S.rayClass u) = 0 :=
                S.starPull_rayClass_of_notMem v u huv_eq (by rwa [Finset.pair_comm])
              have h2 : S.starPull u (S.rayClass v) = 0 :=
                S.starPull_rayClass_of_notMem u v (Ne.symm huv_eq) huv
              have hL : S.starPull v (S.rayClass u * y.val) = 0 := by rw [map_mul, h1, zero_mul]
              have hR : S.starPull u (S.rayClass v * y.val) = 0 := by rw [map_mul, h2, zero_mul]
              trans 0
              · exact (congrArg (degStar v) (Subtype.ext hL)).trans (map_zero _)
              · exact ((congrArg (degStar u) (Subtype.ext hR)).trans (map_zero _)).symm
        have hmon_mem : ∀ (a : V →₀ ℕ) (k : ℕ), a.degree = k →
            Ideal.Quotient.mk S.chowIdeal (MvPolynomial.monomial a (1 : ℝ)) ∈ S.piece k := by
          intro a k hk
          refine S.mem_piece_iff.mpr ⟨MvPolynomial.monomial a 1, ?_, rfl⟩
          exact MvPolynomial.isHomogeneous_monomial (1 : ℝ) hk
        let evalAt (v : V) (b : V →₀ ℕ) (hb : b.degree = d'' + 1) : ℝ :=
          degStar v (S.starPullPiece v (d'' + 1)
            ⟨Ideal.Quotient.mk S.chowIdeal (MvPolynomial.monomial b 1),
              hmon_mem b (d'' + 1) hb⟩)
        have hsub_deg : ∀ (a : V →₀ ℕ) (v : V), a.degree = d'' + 2 → v ∈ a.support →
            (a - Finsupp.single v 1).degree = d'' + 1 := by
          intro a v ha hv
          have hpos : 1 ≤ a v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
          have hEq : Finsupp.single v 1 + (a - Finsupp.single v 1) = a := by
            ext x; simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
            by_cases hxv : x = v
            · subst hxv; rw [Finsupp.single_eq_same]; omega
            · rw [Finsupp.single_eq_of_ne hxv]; omega
          have := congrArg Finsupp.degree hEq
          rw [finsupp_degree_add', Finsupp.degree_single] at this; omega
        have heval_indep : ∀ (a : V →₀ ℕ) (ha : a.degree = d'' + 2) (u v : V)
            (hu : u ∈ a.support) (hv : v ∈ a.support),
            evalAt u (a - Finsupp.single u 1) (hsub_deg a u ha hu) =
              evalAt v (a - Finsupp.single v 1) (hsub_deg a v ha hv) := by
          intro a ha u v hu hv
          by_cases huv : u = v
          · subst huv; rfl
          · let b : V →₀ ℕ := a - Finsupp.single u 1 - Finsupp.single v 1
            have hpu : 1 ≤ a u := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hu)
            have hpv : 1 ≤ a v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
            have hdecomp : ∀ (p q : V), p ≠ q → 1 ≤ a q →
                a - Finsupp.single p 1 =
                  Finsupp.single q 1 + (a - Finsupp.single p 1 - Finsupp.single q 1) := by
              intro p q hpq hq
              ext x; simp only [FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
              by_cases hxp : x = p
              · subst hxp; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hpq]; omega
              · by_cases hxq : x = q
                · subst hxq
                  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Ne.symm hpq)]; omega
                · rw [Finsupp.single_eq_of_ne hxp, Finsupp.single_eq_of_ne hxq]; omega
            have hau : a - Finsupp.single u 1 = Finsupp.single v 1 + b :=
              hdecomp u v huv hpv
            have hb_comm : a - Finsupp.single v 1 - Finsupp.single u 1 = b := by
              ext x; simp only [b, Finsupp.coe_tsub, Pi.sub_apply]; omega
            have hav : a - Finsupp.single v 1 = Finsupp.single u 1 + b :=
              hb_comm ▸ hdecomp v u (Ne.symm huv) hpu
            have hbdeg : b.degree = d'' := by
              have h1 := congrArg Finsupp.degree hau
              rw [hsub_deg a u ha hu, finsupp_degree_add', Finsupp.degree_single] at h1; omega
            have hsw := hswap v u ⟨Ideal.Quotient.mk S.chowIdeal (MvPolynomial.monomial b 1),
              hmon_mem b d'' hbdeg⟩
            have hL : evalAt u (a - Finsupp.single u 1) (hsub_deg a u ha hu) =
                degStar u ⟨S.starPull u (S.rayClass v *
                  Ideal.Quotient.mk S.chowIdeal (MvPolynomial.monomial b 1)),
                  S.starPull_mem_piece u (by
                    simpa [add_comm] using
                      SetLike.GradedMul.mul_mem
                        (S.rayClass_mem_one v) (hmon_mem b d'' hbdeg))⟩ := by
              refine congrArg (degStar u) (Subtype.ext (congrArg (S.starPull u) ?_))
              change Ideal.Quotient.mk S.chowIdeal (MvPolynomial.monomial _ 1) = _
              have h1 : MvPolynomial.monomial (a - Finsupp.single u 1) (1 : ℝ) =
                  MvPolynomial.X v * MvPolynomial.monomial b 1 := by
                rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hau]
              rw [h1, map_mul]; rfl
            have hR : evalAt v (a - Finsupp.single v 1) (hsub_deg a v ha hv) =
                degStar v ⟨S.starPull v (S.rayClass u *
                  Ideal.Quotient.mk S.chowIdeal (MvPolynomial.monomial b 1)),
                  S.starPull_mem_piece v (by
                    simpa [add_comm] using
                      SetLike.GradedMul.mul_mem
                        (S.rayClass_mem_one u) (hmon_mem b d'' hbdeg))⟩ := by
              refine congrArg (degStar v) (Subtype.ext (congrArg (S.starPull v) ?_))
              change Ideal.Quotient.mk S.chowIdeal (MvPolynomial.monomial _ 1) = _
              have h1 : MvPolynomial.monomial (a - Finsupp.single v 1) (1 : ℝ) =
                  MvPolynomial.X u * MvPolynomial.monomial b 1 := by
                rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, hav]
              rw [h1, map_mul]; rfl
            rw [hL, hR, hsw]
        let monDeg (a : V →₀ ℕ) : ℝ :=
          if ha : a.degree = d'' + 2 then
            have hne : a.support.Nonempty := by
              by_contra h
              rw [Finset.not_nonempty_iff_eq_empty] at h
              have hsum : ∑ v ∈ a.support, a v = d'' + 2 := ha
              rw [h, Finset.sum_empty] at hsum; omega
            evalAt hne.choose (a - Finsupp.single hne.choose 1)
              (hsub_deg a hne.choose ha hne.choose_spec)
          else 0
        have hmonDeg_eq : ∀ (v : V) (b : V →₀ ℕ) (hb : b.degree = d'' + 1),
            monDeg (Finsupp.single v 1 + b) = evalAt v b hb := by
          intro v b hb
          have ha : (Finsupp.single v 1 + b).degree = d'' + 2 := by
            rw [finsupp_degree_add', Finsupp.degree_single, hb]; omega
          have hv : v ∈ (Finsupp.single v 1 + b).support := by
            rw [Finsupp.mem_support_iff, FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same]
            omega
          dsimp only [monDeg]
          split_ifs
          refine (heval_indep (Finsupp.single v 1 + b) ha _ v (Exists.choose_spec _) hv).trans ?_
          have hsub : Finsupp.single v 1 + b - Finsupp.single v 1 = b := by
            ext x; simp only [Finsupp.coe_tsub, FunLike.coe_add, Pi.sub_apply, Pi.add_apply]
            omega
          simp only [evalAt, hsub]
        let degPoly : MvPolynomial V ℝ →ₗ[ℝ] ℝ :=
          { toFun := fun p ↦ ∑ a ∈ p.support, p.coeff a * monDeg a
            map_add' := fun p q ↦ by
              have hsub_p : p.support ⊆ (p + q).support ∪ p.support ∪ q.support := by
                intro a ha; exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)
              have hsub_q : q.support ⊆ (p + q).support ∪ p.support ∪ q.support :=
                Finset.subset_union_right
              have hsub_pq : (p + q).support ⊆ (p + q).support ∪ p.support ∪ q.support := by
                intro a ha; exact Finset.mem_union_left _ (Finset.mem_union_left _ ha)
              rw [Finset.sum_subset hsub_pq (fun a _ hnot ↦ by
                    rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]),
                Finset.sum_subset hsub_p (fun a _ hnot ↦ by
                    rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]),
                Finset.sum_subset hsub_q (fun a _ hnot ↦ by
                    rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]),
                ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [AddMonoidAlgebra.coeff_add, add_apply, add_mul]
            map_smul' := fun c p ↦ by
              have hsub : (c • p).support ⊆ p.support := fun a ha ↦ by
                rw [MvPolynomial.mem_support_iff] at ha ⊢
                rw [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul] at ha
                exact right_ne_zero_of_mul ha
              rw [Finset.sum_subset hsub (fun a _ hnot ↦ by
                    rw [MvPolynomial.notMem_support_iff.mp hnot, zero_mul]),
                RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rw [AddMonoidAlgebra.coeff_smul, smul_apply, smul_eq_mul, mul_assoc] }
        have hdegPoly_monomial : ∀ (a : V →₀ ℕ) (c : ℝ),
            degPoly (MvPolynomial.monomial a c) = c * monDeg a := by
          intro a c
          by_cases hc : c = 0
          · subst hc; simp
          · simp only [degPoly, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.support_monomial,
              hc, ite_false, Finset.sum_singleton, MvPolynomial.coeff_monomial, ite_true]
        have hdegPoly_X_mul : ∀ (v : V) (q : MvPolynomial V ℝ) (hq : q.IsHomogeneous (d'' + 1)),
            degPoly (MvPolynomial.X v * q) =
              degStar v (S.starPullPiece v (d'' + 1)
                ⟨Ideal.Quotient.mk S.chowIdeal q, S.mem_piece_iff.mpr ⟨q, hq, rfl⟩⟩) := by
          intro v q hq
          conv_lhs => rw [q.as_sum, Finset.mul_sum, map_sum]
          have hR_sum :
              (⟨Ideal.Quotient.mk S.chowIdeal q, S.mem_piece_iff.mpr ⟨q, hq, rfl⟩⟩ :
                S.piece (d'' + 1)) =
              ∑ b ∈ q.support.attach, q.coeff b.val •
                ⟨Ideal.Quotient.mk S.chowIdeal (MvPolynomial.monomial b.val 1),
                  hmon_mem b.val (d'' + 1) (by
                    have := hq (MvPolynomial.mem_support_iff.mp b.property)
                    rwa [Finsupp.degree_eq_weight_one])⟩ := by
            ext
            rw [Submodule.coe_sum]
            change Ideal.Quotient.mk S.chowIdeal q = _
            conv_lhs => rw [q.as_sum, map_sum]
            rw [← Finset.sum_attach q.support]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            have h1 : MvPolynomial.monomial b.val (q.coeff b.val) =
                MvPolynomial.C (q.coeff b.val) * MvPolynomial.monomial b.val 1 := by
              rw [MvPolynomial.C_mul_monomial, mul_one]
            rw [h1, S.mk_C_mul]; rfl
          rw [hR_sum, map_sum, map_sum, ← Finset.sum_attach q.support]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hbdeg : b.val.degree = d'' + 1 := by
            have := hq (MvPolynomial.mem_support_iff.mp b.property)
            rwa [Finsupp.degree_eq_weight_one]
          have hXmul : MvPolynomial.X v * MvPolynomial.monomial b.val (q.coeff b.val) =
              MvPolynomial.monomial (Finsupp.single v 1 + b.val) (q.coeff b.val) := by
            rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
          rw [hXmul, hdegPoly_monomial, hmonDeg_eq v b.val hbdeg, map_smul, map_smul, smul_eq_mul]
        have hdegPoly_mul_chow : ∀ {i j : ℕ} {a b : MvPolynomial V ℝ},
            1 ≤ i → i + j = d'' + 2 → a.IsHomogeneous i → b.IsHomogeneous j →
            b ∈ S.chowIdeal → degPoly (a * b) = 0 := by
          intro i j a b hi hij ha hb hbm
          conv_lhs => rw [a.as_sum, Finset.sum_mul, map_sum]
          refine Finset.sum_eq_zero fun m hm ↦ ?_
          have hmdeg : m.degree = i := by
            have := ha (MvPolynomial.mem_support_iff.mp hm)
            rwa [Finsupp.degree_eq_weight_one]
          have hne : m.support.Nonempty := by
            by_contra h
            rw [Finset.not_nonempty_iff_eq_empty] at h
            have hsum : ∑ x ∈ m.support, m x = i := hmdeg
            rw [h, Finset.sum_empty] at hsum; omega
          let v := hne.choose
          have hv : v ∈ m.support := hne.choose_spec
          have hpos : 1 ≤ m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
          let m' := m - Finsupp.single v 1
          have hm_eq : m = Finsupp.single v 1 + m' := by
            ext x; simp only [m', FunLike.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply]
            by_cases hxv : x = v
            · subst hxv; rw [Finsupp.single_eq_same]; omega
            · rw [Finsupp.single_eq_of_ne hxv]; omega
          have hm'deg : m'.degree = i - 1 := by
            have := congrArg Finsupp.degree hm_eq
            rw [finsupp_degree_add', Finsupp.degree_single] at this; omega
          have hfac : MvPolynomial.monomial m (a.coeff m) * b =
              MvPolynomial.X v * (MvPolynomial.monomial m' (a.coeff m) * b) := by
            rw [← mul_assoc, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
              ← hm_eq]
          have hqhom : (MvPolynomial.monomial m' (a.coeff m) * b).IsHomogeneous (d'' + 1) := by
            have h1 : (MvPolynomial.monomial m' (a.coeff m)).IsHomogeneous (i - 1) :=
              MvPolynomial.isHomogeneous_monomial (a.coeff m) hm'deg
            have h2 := h1.mul hb
            have hdeg_eq : i - 1 + j = d'' + 1 := by omega
            rwa [hdeg_eq] at h2
          rw [hfac, hdegPoly_X_mul v _ hqhom]
          have h0 : Ideal.Quotient.mk S.chowIdeal (MvPolynomial.monomial m' (a.coeff m) * b) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (S.chowIdeal.mul_mem_left _ hbm)
          have hsub0 : (⟨Ideal.Quotient.mk S.chowIdeal (MvPolynomial.monomial m' (a.coeff m) * b),
              S.mem_piece_iff.mpr ⟨_, hqhom, rfl⟩⟩ : S.piece (d'' + 1)) = 0 := Subtype.ext h0
          rw [hsub0, map_zero, map_zero]
        have hvan : ∀ p : MvPolynomial V ℝ, p.IsHomogeneous (d'' + 2) → p ∈ S.chowIdeal →
            degPoly p = 0 := by
          intro p hp hmem
          obtain ⟨u, hu, q, hq, rfl⟩ := Submodule.mem_sup.mp hmem
          have h1 : degPoly (u + q) =
              degPoly (MvPolynomial.homogeneousComponent (d'' + 2) u) +
                degPoly (MvPolynomial.homogeneousComponent (d'' + 2) q) := by
            rw [← map_add, ← map_add, MvPolynomial.homogeneousComponent_eq_self hp]
          rw [h1]
          have hmul_step : ∀ (a b : MvPolynomial V ℝ), b ∈ S.chowIdeal →
              degPoly (MvPolynomial.homogeneousComponent (d'' + 2) b) = 0 →
              degPoly (MvPolynomial.homogeneousComponent (d'' + 2) (a * b)) = 0 := by
            intro a b hbm ihb
            rw [MvPolynomial.homogeneousComponent_mul, map_sum]
            refine Finset.sum_eq_zero fun ij hij ↦ ?_
            have hij_eq : ij.1 + ij.2 = d'' + 2 := Finset.mem_antidiagonal.mp hij
            rcases Nat.eq_zero_or_pos ij.1 with h0 | hpos
            · have hj : ij.2 = d'' + 2 := by omega
              rw [h0, hj, MvPolynomial.homogeneousComponent_zero, ← MvPolynomial.algebraMap_eq,
                ← Algebra.smul_def, map_smul, ihb, smul_zero]
            · exact hdegPoly_mul_chow hpos hij_eq
                (MvPolynomial.homogeneousComponent_isHomogeneous ij.1 a)
                (MvPolynomial.homogeneousComponent_isHomogeneous ij.2 b)
                (MvPolynomial.homogeneousComponent_mem_of_mem S.isHomogeneous_chowIdeal hbm ij.2)
          have hu0 : degPoly (MvPolynomial.homogeneousComponent (d'' + 2) u) = 0 := by
            refine Submodule.span_induction (fun _ ⟨τ, hτ, hEq⟩ ↦ ?_) (by simp)
              (fun _ _ _ _ ha hb ↦ by rw [map_add, map_add, ha, hb, add_zero])
              (fun a b hbm ihb ↦ by
                rw [smul_eq_mul]; exact hmul_step a b (Ideal.mem_sup_left hbm) ihb)
              hu
            rw [hEq]
            have hhom :
                (∏ w ∈ τ, (MvPolynomial.X w : MvPolynomial V ℝ)).IsHomogeneous τ.card := by
              simpa using MvPolynomial.IsHomogeneous.prod τ _ (fun _ ↦ 1)
                fun w _ ↦ MvPolynomial.isHomogeneous_X ℝ w
            by_cases hcard : τ.card = d'' + 2
            · rw [MvPolynomial.homogeneousComponent_eq_self (hcard ▸ hhom)]
              have hne : τ.Nonempty := Finset.card_pos.mp (by omega)
              obtain ⟨v, hv⟩ := hne
              rw [← Finset.mul_prod_erase τ _ hv]
              have hqhom :
                  (∏ w ∈ τ.erase v, (MvPolynomial.X w : MvPolynomial V ℝ)).IsHomogeneous
                    (d'' + 1) := by
                have hce : (τ.erase v).card = d'' + 1 := by
                  rw [Finset.card_erase_of_mem hv, hcard]; omega
                simpa [hce] using MvPolynomial.IsHomogeneous.prod (τ.erase v) _ (fun _ ↦ 1)
                  fun w _ ↦ MvPolynomial.isHomogeneous_X ℝ w
              rw [hdegPoly_X_mul v _ hqhom]
              have hmk : Ideal.Quotient.mk S.chowIdeal (∏ w ∈ τ.erase v, MvPolynomial.X w) =
                  S.coneMonomial (τ.erase v) := by
                rw [coneMonomial_def, map_prod]; rfl
              have h0 : S.starPull v (Ideal.Quotient.mk S.chowIdeal
                  (∏ w ∈ τ.erase v, MvPolynomial.X w)) = 0 := by
                rw [hmk]; exact S.starPull_coneMonomial_erase_eq_zero_of_notMem hv hτ
              exact (congrArg (degStar v) (Subtype.ext h0)).trans (map_zero _)
            · rw [MvPolynomial.homogeneousComponent_of_mem hhom]
              simp [show d'' + 2 ≠ τ.card from Ne.symm hcard]
          have hq0 : degPoly (MvPolynomial.homogeneousComponent (d'' + 2) q) = 0 := by
            refine Submodule.span_induction (fun _ ⟨f, _, hEq⟩ ↦ ?_) (by simp)
              (fun _ _ _ _ ha hb ↦ by rw [map_add, map_add, ha, hb, add_zero])
              (fun a b hbm ihb ↦ by
                rw [smul_eq_mul]; exact hmul_step a b (Ideal.mem_sup_right hbm) ihb)
              hq
            rw [hEq, MvPolynomial.homogeneousComponent_of_mem (isHomogeneous_linFormPoly f)]
            simp [show d'' + 2 ≠ 1 by omega]
          rw [hu0, hq0, add_zero]
        have hvan' : ∀ p : MvPolynomial V ℝ, p.IsHomogeneous S.dim → p ∈ S.chowIdeal →
            degPoly p = 0 := fun p hp ↦ hvan p (hd2 ▸ hp)
        let deg := descendPieceFunctional S degPoly hvan'
        have hdeg_mul_star : ∀ (v : V) (y : S.piece (S.dim - 1)),
            deg ⟨S.rayClass v * y.val, by
                have hpos : 1 ≤ S.dim := by omega
                have hm := SetLike.GradedMul.mul_mem (S.rayClass_mem_one v) y.property
                rwa [Nat.add_sub_of_le hpos] at hm⟩ =
              degStar v (S.starPullPiece v (d'' + 1)
                ⟨y.val, by
                  have h1 : S.dim - 1 = d'' + 1 := by omega
                  exact h1 ▸ y.property⟩) := by
          intro v y
          have hy1 : y.val ∈ S.piece (d'' + 1) := by
            have h1 : S.dim - 1 = d'' + 1 := by omega
            exact h1 ▸ y.property
          obtain ⟨q, hq, hqmk⟩ := S.mem_piece_iff.mp hy1
          have hXq_hom : (MvPolynomial.X v * q).IsHomogeneous (d'' + 2) := by
            have h1 := (MvPolynomial.isHomogeneous_X ℝ v).mul hq
            have hdeg : 1 + (d'' + 1) = d'' + 2 := by omega
            exact hdeg ▸ h1
          have hXq_mk : Ideal.Quotient.mk S.chowIdeal (MvPolynomial.X v * q) =
              S.rayClass v * y.val := by
            rw [map_mul, hqmk]; rfl
          have hEq : (⟨S.rayClass v * y.val, by
              have hpos : 1 ≤ S.dim := by omega
              have hm := SetLike.GradedMul.mul_mem (S.rayClass_mem_one v) y.property
              rwa [Nat.add_sub_of_le hpos] at hm⟩ : S.piece S.dim) =
              ⟨Ideal.Quotient.mk S.chowIdeal (MvPolynomial.X v * q),
                S.mem_piece_iff.mpr ⟨MvPolynomial.X v * q, hd2.symm ▸ hXq_hom, rfl⟩⟩ :=
            Subtype.ext hXq_mk.symm
          rw [hEq, descendPieceFunctional_apply S degPoly hvan' (MvPolynomial.X v * q)
            (hd2.symm ▸ hXq_hom), hdegPoly_X_mul v q hq]
          exact congrArg (degStar v) (Subtype.ext (congrArg (S.starPull v) hqmk))
        refine ⟨deg, fun σ hσ hcard ↦ ?_, fun v deg_v hdeg_v y ↦ ?_⟩
        · have hne : σ.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨v, hv⟩ := hne
          have hce : (σ.erase v).card = S.dim - 1 := by
            rw [Finset.card_erase_of_mem hv, hcard]
          have hmul_eq : S.coneMonomial σ = S.rayClass v * S.coneMonomial (σ.erase v) := by
            conv_lhs =>
              rw [← Finset.insert_erase hv, S.coneMonomial_insert (Finset.notMem_erase v σ)]
          have h1 := hdeg_mul_star v ⟨S.coneMonomial (σ.erase v),
            hce ▸ S.coneMonomial_mem_piece (σ.erase v)⟩
          have hL :
              (⟨S.coneMonomial σ, hcard ▸ S.coneMonomial_mem_piece σ⟩ : S.piece S.dim) =
              ⟨S.rayClass v * S.coneMonomial (σ.erase v), by
                have hpos : 1 ≤ S.dim := by omega
                have hm := SetLike.GradedMul.mul_mem (S.rayClass_mem_one v)
                  (hce ▸ S.coneMonomial_mem_piece (σ.erase v))
                rwa [Nat.add_sub_of_le hpos] at hm⟩ := Subtype.ext hmul_eq
          rw [hL, h1]
          have hpair : ∀ w ∈ σ.erase v, w ≠ v ∧ ({v, w} : Finset V) ∈ S.cones :=
            fun w hw ↦ ⟨(Finset.mem_erase.mp hw).1, S.down_closed hσ fun z hz ↦ by
              rcases Finset.mem_insert.mp hz with rfl | hz'
              · exact hv
              · rw [Finset.mem_singleton.mp hz']; exact Finset.mem_of_mem_erase hw⟩
          let emb : {x : V // x ∈ σ.erase v} ↪ S.StarVert v :=
            ⟨fun x ↦ ⟨x.val, hpair x.val x.property⟩,
              fun _ _ h ↦ Subtype.ext (congrArg (fun z : S.StarVert v ↦ z.val) h)⟩
          let τ' : Finset (S.StarVert v) := (σ.erase v).attach.map emb
          have hlift : S.starLift v τ' = σ.erase v := by
            ext x
            simp only [mem_starLift_iff, Finset.mem_map, Finset.mem_attach, true_and, τ']
            constructor
            · rintro ⟨w, ⟨a, rfl⟩, rfl⟩; exact a.property
            · intro hx; exact ⟨emb ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
          have hτ'_mem : τ' ∈ (S.star v).cones := by
            rw [mem_star_cones_iff, hlift, Finset.insert_erase hv]; exact hσ
          have hτ'_card : τ'.card = d'' + 1 := by
            have := congrArg Finset.card hlift
            rw [S.card_starLift] at this; omega
          have hpull : S.starPull v (S.coneMonomial (σ.erase v)) =
              (S.star v).coneMonomial τ' := by
            rw [← hlift, S.starPull_coneMonomial_starLift v τ']
          exact (congrArg (degStar v) (Subtype.ext hpull)).trans
            (hdegStar_cone v τ' hτ'_mem hτ'_card)
        · rw [hdeg_mul_star v y]
          have heq_fn : deg_v = (hstar_ex v).choose :=
            (S.star v).linearMap_piece_dim_eq_of_coneMonomial fun τ hτ hc ↦ by
              rw [hdeg_v τ hτ hc, (hstar_ex v).choose_spec.1 τ hτ hc]
          rw [heq_fn]
          rfl

/-- The unique normalized degree functional `deg : S.piece S.dim →ₗ[ℝ] ℝ` on a balanced
simplicial fan `S`, sending every maximal cone monomial to `1`. -/
noncomputable def balancedDeg {S : SimplicialFan V} (hbal : S.IsBalanced) :
    S.piece S.dim →ₗ[ℝ] ℝ :=
  (exists_balancedDeg_aux S.dim S rfl hbal).choose

/-- On every maximal cone `σ` (`σ.card = S.dim`), `balancedDeg` equals `1`. -/
@[simp] theorem balancedDeg_coneMonomial {S : SimplicialFan V} (hbal : S.IsBalanced)
    {σ : Finset V} (hσ : σ ∈ S.cones) (hc : σ.card = S.dim) :
    S.balancedDeg hbal ⟨S.coneMonomial σ, hc ▸ S.coneMonomial_mem_piece σ⟩ = 1 :=
  (exists_balancedDeg_aux S.dim S rfl hbal).choose_spec.1 σ hσ hc

/-- Star compatibility of `balancedDeg`: `deg_S(x_v · y) = deg_{star v}(ι_v^*(y))`. -/
theorem balancedDeg_rayClass_mul {S : SimplicialFan V} (hbal : S.IsBalanced)
    (v : V) (y : S.piece (S.dim - 1)) :
    S.balancedDeg hbal ⟨S.rayClass v * y.val, by
        have hpos : 1 ≤ S.dim := by simpa using S.card_le_dim (S.singleton_mem v)
        have hm := SetLike.GradedMul.mul_mem (S.rayClass_mem_one v) y.property
        rwa [Nat.add_sub_of_le hpos] at hm⟩ =
      (S.star v).balancedDeg
          (hbal.star v) ⟨S.starPull v y.val, S.starPull_mem_piece v y.property⟩ :=
  (exists_balancedDeg_aux S.dim S rfl hbal).choose_spec.2 v
    ((S.star v).balancedDeg (hbal.star v))
    (fun _ hτ hc ↦ (S.star v).balancedDeg_coneMonomial (hbal.star v) hτ hc) y

/-- Uniqueness of `balancedDeg`: any linear functional sending maximal cones to `1` equals
`balancedDeg`. -/
theorem balancedDeg_eq_of_coneMonomial {S : SimplicialFan V} (hbal : S.IsBalanced)
    (φ : S.piece S.dim →ₗ[ℝ] ℝ)
    (hφ : ∀ σ ∈ S.cones, ∀ hc : σ.card = S.dim,
      φ ⟨S.coneMonomial σ, hc ▸ S.coneMonomial_mem_piece σ⟩ = 1) :
    φ = S.balancedDeg hbal :=
  S.linearMap_piece_dim_eq_of_coneMonomial fun σ hσ hc ↦ by
    rw [hφ σ hσ hc, S.balancedDeg_coneMonomial hbal hσ hc]

/-- Invariance of `balancedDeg` under fan isomorphisms. -/
theorem balancedDeg_fanIso {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] {S₁ : SimplicialFan V₁} {S₂ : SimplicialFan V₂}
    (e : FanIso S₁ S₂) (hbal₁ : S₁.IsBalanced) (hbal₂ : S₂.IsBalanced)
    (x : S₁.piece S₁.dim) :
    S₂.balancedDeg hbal₂ ⟨e.chowEquiv x.val, e.dim_eq ▸ e.chowEquiv_mem_piece x.property⟩ =
      S₁.balancedDeg hbal₁ x := by
  let φ : S₁.piece S₁.dim →ₗ[ℝ] ℝ :=
    (S₂.balancedDeg hbal₂).comp
      ((LinearEquiv.ofEq _ _ (congrArg S₂.piece e.dim_eq)).toLinearMap.comp
        (e.pieceEquiv S₁.dim).toLinearMap)
  have hφ : φ = S₁.balancedDeg hbal₁ :=
    S₁.balancedDeg_eq_of_coneMonomial hbal₁ φ fun σ hσ hc ↦ by
      have hσ₂ : σ.map e.toEquiv.toEmbedding ∈ S₂.cones := (e.cones_iff σ).mp hσ
      have hc₂ : (σ.map e.toEquiv.toEmbedding).card = S₂.dim := by
        rw [Finset.card_map, ← e.dim_eq]; exact hc
      let mσ : S₁.piece S₁.dim :=
        ⟨S₁.coneMonomial σ, hc ▸ S₁.coneMonomial_mem_piece σ⟩
      have hEq : ((LinearEquiv.ofEq _ _ (congrArg S₂.piece e.dim_eq))
          (e.pieceEquiv S₁.dim mσ) : S₂.piece S₂.dim) =
          ⟨S₂.coneMonomial (σ.map e.toEquiv.toEmbedding),
            hc₂ ▸ S₂.coneMonomial_mem_piece _⟩ := by
        ext; exact e.chowEquiv_coneMonomial σ
      exact (congrArg (S₂.balancedDeg hbal₂) hEq).trans
        (S₂.balancedDeg_coneMonomial hbal₂ hσ₂ hc₂)
  have hx := congrArg (fun f : S₁.piece S₁.dim →ₗ[ℝ] ℝ ↦ f x) hφ
  have hEq : (LinearEquiv.ofEq _ _ (congrArg S₂.piece e.dim_eq)) (e.pieceEquiv S₁.dim x) =
      ⟨e.chowEquiv x.val, e.dim_eq ▸ e.chowEquiv_mem_piece x.property⟩ := Subtype.ext rfl
  rw [← hEq]; exact hx

end Balancing

/-! ### 2. Base Fans: Point Fan and Projective Line Fan -/

section BaseFans

/-- The `0`-dimensional point fan on `Empty`. -/
def pointFan : SimplicialFan Empty where
  dim := 0
  cones := {∅}
  empty_mem := Finset.mem_singleton_self _
  singleton_mem v := v.elim
  down_closed {σ τ} hσ hτσ := by
    rw [Finset.mem_singleton.mp hσ] at hτσ
    rw [Finset.subset_empty.mp hτσ]
    exact Finset.mem_singleton_self _
  card_le_dim {σ} hσ := by rw [Finset.mem_singleton.mp hσ]; simp
  pure {σ} hσ := ⟨∅, Finset.mem_singleton_self _, by rw [Finset.mem_singleton.mp hσ], rfl⟩
  linForms := ⊥
  simplicial _ _ := ⟨0, Submodule.zero_mem _, fun v _ ↦ v.elim⟩

@[simp] lemma pointFan_dim : pointFan.dim = 0 := rfl

lemma isBalanced_pointFan : pointFan.IsBalanced := fun _ _ hcard ↦ by
  simp [pointFan] at hcard

/-- The `1`-dimensional complete fan of `ℙ¹` on `Bool`. -/
def projLineFan : SimplicialFan Bool where
  dim := 1
  cones := {∅, {false}, {true}}
  empty_mem := by simp
  singleton_mem b := by cases b <;> simp
  down_closed {σ τ} hσ hτσ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ ⊢
    rcases hσ with rfl | rfl | rfl
    · exact Or.inl (Finset.subset_empty.mp hτσ)
    · rcases Finset.subset_singleton_iff.mp hτσ with rfl | rfl <;> simp
    · rcases Finset.subset_singleton_iff.mp hτσ with rfl | rfl <;> simp
  card_le_dim {σ} hσ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl <;> simp
  pure {σ} hσ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl
    · exact ⟨{true}, by simp, Finset.empty_subset _, rfl⟩
    · exact ⟨{false}, by simp, Finset.Subset.rfl, rfl⟩
    · exact ⟨{true}, by simp, Finset.Subset.rfl, rfl⟩
  linForms :=
    { carrier := {f : Bool → ℝ | f false + f true = 0}
      add_mem' := fun {f g} hf hg ↦ by
        have hf' : f false + f true = 0 := hf
        have hg' : g false + g true = 0 := hg
        change (f false + g false) + (f true + g true) = 0; linarith
      zero_mem' := by simp
      smul_mem' := fun c {f} hf ↦ by
        have hf' : f false + f true = 0 := hf
        change c * f false + c * f true = 0
        calc c * f false + c * f true = c * (f false + f true) := by ring
          _ = 0 := by rw [hf', mul_zero] }
  simplicial {σ} hσ c := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl | rfl
    · exact ⟨0, by change (0 : ℝ) + 0 = 0; simp,
        fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    · refine ⟨fun b ↦ if b then -c false else c false,
        by change c false + -c false = 0; ring, ?_⟩
      intro v hv; rw [Finset.mem_singleton.mp hv]; simp
    · refine ⟨fun b ↦ if b then c true else -c true,
        by change -c true + c true = 0; ring, ?_⟩
      intro v hv; rw [Finset.mem_singleton.mp hv]; simp

@[simp] lemma projLineFan_dim : projLineFan.dim = 1 := rfl

lemma mem_projLineFan_cones_iff {σ : Finset Bool} :
    σ ∈ projLineFan.cones ↔ σ = ∅ ∨ σ = {false} ∨ σ = {true} := by
  simp [projLineFan]

lemma mem_projLineFan_linForms_iff {f : Bool → ℝ} :
    f ∈ projLineFan.linForms ↔ f false + f true = 0 := Iff.rfl

lemma isBalanced_projLineFan : projLineFan.IsBalanced := by
  intro τ _ hcard f hf _
  have hτ0 : τ = ∅ := Finset.card_eq_zero.mp (by rw [projLineFan_dim] at hcard; omega)
  subst hτ0
  have hfil : Finset.univ.filter
      (fun w : Bool ↦ w ∉ (∅ : Finset Bool) ∧ insert w ∅ ∈ projLineFan.cones) =
      Finset.univ := by
    ext b; cases b <;> simp [projLineFan]
  rw [hfil, Fintype.sum_bool, add_comm]
  exact hf

lemma projLineFan_rayClass_false_eq_true :
    projLineFan.rayClass false = projLineFan.rayClass true := by
  have hf : (fun b : Bool ↦ if b then (1 : ℝ) else -1) ∈ projLineFan.linForms := by
    change (-1 : ℝ) + 1 = 0; ring
  have h0 := projLineFan.sum_smul_rayClass_eq_zero hf
  rw [Fintype.sum_bool] at h0
  have h1 : projLineFan.rayClass true + -projLineFan.rayClass false = 0 := by
    simpa using h0
  exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h1)).symm

/-- Every star of `projLineFan` is isomorphic to `pointFan`. -/
def projLineFanStarIso (b : Bool) : FanIso (projLineFan.star b) pointFan := by
  have hempty : IsEmpty (projLineFan.StarVert b) := ⟨fun w ↦ by
    have hc := projLineFan.card_le_dim w.property.2
    rw [Finset.card_pair (Ne.symm w.property.1), projLineFan_dim] at hc
    omega⟩
  exact
    { toEquiv := Equiv.equivOfIsEmpty (projLineFan.StarVert b) Empty
      dim_eq := by simp [projLineFan_dim]
      cones_iff := fun σ ↦ by
        have hσ0 : σ = ∅ := Finset.eq_empty_of_isEmpty σ
        subst hσ0
        simp [(projLineFan.star b).empty_mem, pointFan.empty_mem]
      linForms_iff := fun f ↦ by
        have hf0 : f = 0 := funext fun x ↦ x.elim
        subst hf0
        have hcomp :
            (0 : Empty → ℝ) ∘ Equiv.equivOfIsEmpty (projLineFan.StarVert b) Empty = 0 :=
          funext fun x ↦ hempty.elim x
        rw [hcomp]
        simp }

end BaseFans

/-! ### 3. Non-Recursive Nef and Ample Cones -/

section AmpleNef
variable {V : Type} [Fintype V] [DecidableEq V]

/-- A degree-`1` class `h ∈ S.piece 1` is **nef** if around every cone `τ ∈ S.cones` it
admits a representative `∑ v, c v • x_v` vanishing on `τ` and nonnegative on rays forming
a cone with `τ`. -/
def IsNef (S : SimplicialFan V) (h : S.piece 1) : Prop :=
  ∀ τ ∈ S.cones, ∃ c : V → ℝ,
    (h : S.ChowRing) = ∑ v : V, c v • S.rayClass v ∧
    (∀ v ∈ τ, c v = 0) ∧
    (∀ v : V, v ∉ τ → insert v τ ∈ S.cones → 0 ≤ c v)

/-- A degree-`1` class `h ∈ S.piece 1` is **ample** if around every cone `τ ∈ S.cones` it
admits a representative `∑ v, c v • x_v` vanishing on `τ` and strictly positive on rays
forming a cone with `τ`. -/
def IsAmple (S : SimplicialFan V) (h : S.piece 1) : Prop :=
  ∀ τ ∈ S.cones, ∃ c : V → ℝ,
    (h : S.ChowRing) = ∑ v : V, c v • S.rayClass v ∧
    (∀ v ∈ τ, c v = 0) ∧
    (∀ v : V, v ∉ τ → insert v τ ∈ S.cones → 0 < c v)

lemma IsAmple.isNef {S : SimplicialFan V} {h : S.piece 1} (hh : S.IsAmple h) : S.IsNef h :=
  fun τ hτ ↦
    let ⟨c, heq, hz, hp⟩ := hh τ hτ
    ⟨c, heq, hz, fun v hv hi ↦ (hp v hv hi).le⟩

lemma IsNef.zero (S : SimplicialFan V) : S.IsNef 0 :=
  fun _ _ ↦ ⟨0, by simp, fun _ _ ↦ rfl, fun _ _ _ ↦ le_rfl⟩

private abbrev HasConeRep (S : SimplicialFan V) (P : ℝ → Prop) (h : S.piece 1) : Prop :=
  ∀ τ ∈ S.cones, ∃ c : V → ℝ,
    (h : S.ChowRing) = ∑ v : V, c v • S.rayClass v ∧
    (∀ v ∈ τ, c v = 0) ∧
    (∀ v : V, v ∉ τ → insert v τ ∈ S.cones → P (c v))

private lemma hasConeRep_add {S : SimplicialFan V} {P₁ P₂ P : ℝ → Prop}
    (hP : ∀ {a b}, P₁ a → P₂ b → P (a + b)) {h₁ h₂ : S.piece 1}
    (h1 : HasConeRep S P₁ h₁) (h2 : HasConeRep S P₂ h₂) :
    HasConeRep S P (h₁ + h₂) := by
  intro τ hτ
  obtain ⟨c₁, heq₁, hz₁, hp₁⟩ := h1 τ hτ
  obtain ⟨c₂, heq₂, hz₂, hp₂⟩ := h2 τ hτ
  refine ⟨c₁ + c₂, ?_, fun v hv ↦ by simp [hz₁ v hv, hz₂ v hv],
    fun v hv hi ↦ hP (hp₁ v hv hi) (hp₂ v hv hi)⟩
  simp [heq₁, heq₂, add_smul, Finset.sum_add_distrib]

lemma IsNef.add {S : SimplicialFan V} {h₁ h₂ : S.piece 1}
    (h1 : S.IsNef h₁) (h2 : S.IsNef h₂) : S.IsNef (h₁ + h₂) :=
  hasConeRep_add add_nonneg h1 h2

lemma IsAmple.add {S : SimplicialFan V} {h₁ h₂ : S.piece 1}
    (h1 : S.IsAmple h₁) (h2 : S.IsAmple h₂) : S.IsAmple (h₁ + h₂) :=
  hasConeRep_add add_pos h1 h2

lemma IsNef.add_isAmple {S : SimplicialFan V} {h₁ h₂ : S.piece 1}
    (h1 : S.IsNef h₁) (h2 : S.IsAmple h₂) : S.IsAmple (h₁ + h₂) :=
  hasConeRep_add add_pos_of_nonneg_of_pos h1 h2

lemma IsAmple.add_isNef {S : SimplicialFan V} {h₁ h₂ : S.piece 1}
    (h1 : S.IsAmple h₁) (h2 : S.IsNef h₂) : S.IsAmple (h₁ + h₂) := by
  rw [add_comm]; exact h2.add_isAmple h1

lemma IsNef.smul_of_nonneg {S : SimplicialFan V} {h : S.piece 1} {t : ℝ}
    (ht : 0 ≤ t) (hh : S.IsNef h) : S.IsNef (t • h) := by
  intro τ hτ
  obtain ⟨c, heq, hz, hp⟩ := hh τ hτ
  refine ⟨t • c, ?_, fun v hv ↦ by simp [hz v hv],
    fun v hv hi ↦ mul_nonneg ht (hp v hv hi)⟩
  simp [heq, Finset.smul_sum, mul_smul]

lemma IsAmple.smul_of_pos {S : SimplicialFan V} {h : S.piece 1} {t : ℝ}
    (ht : 0 < t) (hh : S.IsAmple h) : S.IsAmple (t • h) := by
  intro τ hτ
  obtain ⟨c, heq, hz, hp⟩ := hh τ hτ
  refine ⟨t • c, ?_, fun v hv ↦ by simp [hz v hv],
    fun v hv hi ↦ mul_pos ht (hp v hv hi)⟩
  simp [heq, Finset.smul_sum, mul_smul]

lemma IsAmple.exists_pos_rayClass_sum {S : SimplicialFan V} {h : S.piece 1}
    (hh : S.IsAmple h) :
    ∃ c : V → ℝ, (h : S.ChowRing) = ∑ v : V, c v • S.rayClass v ∧
      ∀ v : V, 0 < c v := by
  obtain ⟨c, heq, _, hp⟩ := hh ∅ S.empty_mem
  exact ⟨c, heq, fun v ↦ hp v (Finset.notMem_empty v) (by simpa using S.singleton_mem v)⟩

lemma IsNef.exists_nonneg_rayClass_sum {S : SimplicialFan V} {h : S.piece 1}
    (hh : S.IsNef h) :
    ∃ c : V → ℝ, (h : S.ChowRing) = ∑ v : V, c v • S.rayClass v ∧
      ∀ v : V, 0 ≤ c v := by
  obtain ⟨c, heq, _, hp⟩ := hh ∅ S.empty_mem
  exact ⟨c, heq, fun v ↦ hp v (Finset.notMem_empty v) (by simpa using S.singleton_mem v)⟩

lemma starPull_sum_smul_rayClass_of_zero (S : SimplicialFan V) (v : V) (c : V → ℝ)
    (hcv : c v = 0) :
    S.starPull v (∑ x : V, c x • S.rayClass x) =
      ∑ w : S.StarVert v, c w.val • (S.star v).rayClass w := by
  rw [map_sum]; exact S.sum_starPull_smul v c hcv

private lemma hasConeRep_starPull {S : SimplicialFan V} {P : ℝ → Prop} {h : S.piece 1}
    (hh : HasConeRep S P h) (v : V) :
    HasConeRep (S.star v) P (S.starPullPiece v 1 h) := by
  intro τ' hτ'
  have hτ : insert v (S.starLift v τ') ∈ S.cones := (S.mem_star_cones_iff v).mp hτ'
  obtain ⟨c, heq, hz, hp⟩ := hh _ hτ
  have hcv : c v = 0 := hz v (Finset.mem_insert_self v _)
  refine ⟨fun w ↦ c w.val, ?_,
    fun w hw ↦ hz w.val (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨w, hw, rfl⟩)),
    fun w hw hi ↦ ?_⟩
  · change S.starPull v h.val = _
    rw [heq, S.starPull_sum_smul_rayClass_of_zero v c hcv]
  · refine hp w.val ?_ ?_
    · intro hm
      rcases Finset.mem_insert.mp hm with h1 | h2
      · exact w.property.1 h1
      · obtain ⟨u, hu, hEq⟩ := Finset.mem_map.mp h2
        exact hw (Subtype.ext hEq ▸ hu)
    · rw [S.insert_starLift_insert v w τ']
      exact (S.mem_star_cones_iff v).mp hi

lemma IsNef.starPull {S : SimplicialFan V} {h : S.piece 1} (hh : S.IsNef h) (v : V) :
    (S.star v).IsNef (S.starPullPiece v 1 h) :=
  hasConeRep_starPull hh v

lemma IsAmple.starPull {S : SimplicialFan V} {h : S.piece 1} (hh : S.IsAmple h) (v : V) :
    (S.star v).IsAmple (S.starPullPiece v 1 h) :=
  hasConeRep_starPull hh v

private lemma hasConeRep_fanIso {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] {S₁ : SimplicialFan V₁} {S₂ : SimplicialFan V₂}
    (e : FanIso S₁ S₂) {P : ℝ → Prop} {h : S₁.piece 1} (hh : HasConeRep S₁ P h) :
    HasConeRep S₂ P (e.pieceEquiv 1 h) := by
  intro τ hτ
  let τ₁ : Finset V₁ := τ.map e.toEquiv.symm.toEmbedding
  have hτ₁ : τ₁ ∈ S₁.cones := (e.symm.cones_iff τ).mp hτ
  obtain ⟨c, heq, hz, hp⟩ := hh τ₁ hτ₁
  refine ⟨c ∘ e.toEquiv.symm, ?_, fun v hv ↦ hz _ (Finset.mem_map.mpr ⟨v, hv, rfl⟩),
    fun v hv hi ↦ hp (e.toEquiv.symm v) (fun hm ↦ by
      obtain ⟨w, hw, hEq⟩ := Finset.mem_map.mp hm
      exact hv (e.toEquiv.symm.injective hEq ▸ hw)) (by
      have h1 := (e.symm.cones_iff (insert v τ)).mp hi
      simpa [τ₁, Finset.map_insert] using h1)⟩
  change e.chowEquiv h.val = _
  rw [heq, map_sum]
  refine Fintype.sum_equiv e.toEquiv _ _ fun x ↦ ?_
  simp

lemma IsNef.fanIso {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] {S₁ : SimplicialFan V₁} {S₂ : SimplicialFan V₂}
    (e : FanIso S₁ S₂) {h : S₁.piece 1} (hh : S₁.IsNef h) :
    S₂.IsNef (e.pieceEquiv 1 h) :=
  hasConeRep_fanIso e hh

lemma IsAmple.fanIso {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁] [Fintype V₂]
    [DecidableEq V₂] {S₁ : SimplicialFan V₁} {S₂ : SimplicialFan V₂}
    (e : FanIso S₁ S₂) {h : S₁.piece 1} (hh : S₁.IsAmple h) :
    S₂.IsAmple (e.pieceEquiv 1 h) :=
  hasConeRep_fanIso e hh

lemma isAmple_pointFan_zero : pointFan.IsAmple 0 :=
  fun _ _ ↦ ⟨0, by simp, fun v _ ↦ v.elim, fun v _ _ ↦ v.elim⟩

lemma isAmple_projLineFan_rayClass :
    projLineFan.IsAmple ⟨projLineFan.rayClass true, projLineFan.rayClass_mem_one true⟩ := by
  intro τ hτ
  simp only [projLineFan, Finset.mem_insert, Finset.mem_singleton] at hτ
  rcases hτ with rfl | rfl | rfl
  · refine ⟨fun _ ↦ 1 / 2, ?_, fun _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ _ _ ↦ by linarith⟩
    rw [Fintype.sum_bool, projLineFan_rayClass_false_eq_true, ← add_smul]
    have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by ring
    rw [h1, one_smul]
  · refine ⟨fun b ↦ if b then 1 else 0, ?_,
      fun v hv ↦ by simp [Finset.mem_singleton.mp hv], ?_⟩
    · rw [Fintype.sum_bool]; simp
    · intro v hv _
      cases v
      · exact absurd (Finset.mem_singleton_self false) hv
      · simp
  · refine ⟨fun b ↦ if b then 0 else 1, ?_,
      fun v hv ↦ by simp [Finset.mem_singleton.mp hv], ?_⟩
    · rw [Fintype.sum_bool, projLineFan_rayClass_false_eq_true]; simp
    · intro v hv _
      cases v
      · simp
      · exact absurd (Finset.mem_singleton_self true) hv

end AmpleNef

end SimplicialFan
