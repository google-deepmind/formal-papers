module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneCurveBound
public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.PlaneIntersection

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.MvPolynomial.Units

/-!
# Reducible Plane Curve Upper Bound over Finite Fields

This module extends the irreducible plane curve bound
(`MvPolynomial.abs_affineHypersurfaceCard_sub_card_le_of_isAbsolutelyIrreducible`) to arbitrary
nonzero bivariate polynomials `g ∈ F[X_0, X_1]`: letting `k` be the number of irreducible factors
of `g` over `AlgebraicClosure F` (counted with multiplicity),
$$N_F(g) \le k \cdot q + (d - 1)(d - 2)\sqrt{q} + d^3,$$
where non-absolutely-irreducible `F`-irreducible factors `p` are bounded by `p.totalDegree ^ 2`
using the `q`-Frobenius automorphism of `AlgebraicClosure F` and Bézout's theorem
(`MvPolynomial.IsRelPrime.natCard_commonAffineZeros_le`).
-/

public section

open scoped Polynomial

namespace MvPolynomial

section ReduciblePlaneCurve

private noncomputable def frobAlgEquiv (F : Type*) [Field F] [Fintype F] :
    AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F := by
  classical
  set p := ringChar F
  have hp_ne0 : p ≠ 0 := by
    intro h0
    have _ : CharP F 0 := h0 ▸ ringChar.charP F
    have _ : CharZero F := CharP.charP_to_charZero F
    exact absurd (Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective)
      (not_infinite_iff_finite.mpr (inferInstance : Finite F))
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right hp_ne0
  have _ : CharP F p := ringChar.charP F
  have _ : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  have _ : Fact p.Prime := ⟨hp_prime⟩
  let n : ℕ := (Classical.choose (FiniteField.card F p) : ℕ+).val
  have hcard : Fintype.card F = p ^ n := (Classical.choose_spec (FiniteField.card F p)).2
  let φ : AlgebraicClosure F →+* AlgebraicClosure F :=
    iterateFrobenius (AlgebraicClosure F) p n
  have hφ_apply : ∀ x : AlgebraicClosure F, φ x = x ^ (Fintype.card F) := fun x ↦ by
    rw [hcard]; rfl
  have hφ_comm : ∀ c : F, φ (algebraMap F (AlgebraicClosure F) c) =
      algebraMap F (AlgebraicClosure F) c := fun c ↦ by
    rw [hφ_apply, ← map_pow, FiniteField.pow_card]
  let ψ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F :=
    { toRingHom := φ
      commutes' := hφ_comm }
  have hψ_surj : Function.Surjective ψ := fun y ↦ by
    have hq_pos : 0 < Fintype.card F := Fintype.card_pos
    let P : (AlgebraicClosure F)[X] := Polynomial.X ^ Fintype.card F - Polynomial.C y
    have hP_deg : P.degree ≠ 0 := by
      have hnat : P.natDegree = Fintype.card F := Polynomial.natDegree_X_pow_sub_C y
      have hne : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < P.natDegree)
      rw [Polynomial.degree_eq_natDegree hne, hnat]
      exact_mod_cast hq_pos.ne'
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_root P hP_deg
    refine ⟨z, ?_⟩
    change φ z = y
    rw [hφ_apply]
    have h0 : z ^ Fintype.card F - y = 0 := by simpa [P, Polynomial.IsRoot.def] using hz
    exact sub_eq_zero.mp h0
  exact AlgEquiv.ofBijective ψ ⟨ψ.injective, hψ_surj⟩

private lemma frobAlgEquiv_apply {F : Type*} [Field F] [Fintype F] (x : AlgebraicClosure F) :
    frobAlgEquiv F x = x ^ Fintype.card F := by
  classical
  set p := ringChar F
  have hp_ne0 : p ≠ 0 := by
    intro h0
    have _ : CharP F 0 := h0 ▸ ringChar.charP F
    have _ : CharZero F := CharP.charP_to_charZero F
    exact absurd (Infinite.of_injective (Nat.cast : ℕ → F) Nat.cast_injective)
      (not_infinite_iff_finite.mpr (inferInstance : Finite F))
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero F p).resolve_right hp_ne0
  have _ : CharP F p := ringChar.charP F
  have _ : CharP (AlgebraicClosure F) p :=
    charP_of_injective_algebraMap (algebraMap F (AlgebraicClosure F)).injective p
  have _ : Fact p.Prime := ⟨hp_prime⟩
  dsimp only [frobAlgEquiv, AlgEquiv.ofBijective_apply]
  change x ^ p ^ (Classical.choose (FiniteField.card F p) : ℕ+).val = x ^ Fintype.card F
  rw [← (Classical.choose_spec (FiniteField.card F p)).2]

private lemma mem_range_algebraMap_iff_frobAlgEquiv_eq {F : Type*} [Field F] [Fintype F]
    (x : AlgebraicClosure F) :
    x ∈ Set.range (algebraMap F (AlgebraicClosure F)) ↔ frobAlgEquiv F x = x := by
  classical
  constructor
  · rintro ⟨c, rfl⟩
    exact (frobAlgEquiv F).commutes c
  · intro hfix
    rw [frobAlgEquiv_apply] at hfix
    set q := Fintype.card F
    have hq2 : 2 ≤ q := by have := Fintype.one_lt_card (α := F); omega
    let P : (AlgebraicClosure F)[X] := Polynomial.X ^ q - Polynomial.X
    have hP_deg : P.natDegree = q := by
      rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow q
      · rw [Polynomial.natDegree_X, Polynomial.natDegree_X_pow]; omega
    have hP_ne : P ≠ 0 := Polynomial.ne_zero_of_natDegree_gt (by omega : 0 < P.natDegree)
    let img : Finset (AlgebraicClosure F) := Finset.univ.image (algebraMap F (AlgebraicClosure F))
    have himg_sub : img ⊆ P.roots.toFinset := by
      intro z hz
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp only [P, q, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, ← map_pow,
        FiniteField.pow_card, sub_self]
    have himg_card : img.card = q := by
      rw [Finset.card_image_of_injective _ (algebraMap F (AlgebraicClosure F)).injective,
        Finset.card_univ]
    have hroots_card : P.roots.toFinset.card ≤ q :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' P).trans hP_deg.le)
    have heq_set : img = P.roots.toFinset :=
      Finset.eq_of_subset_of_card_le himg_sub (by omega)
    have hx_mem : x ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]
      simp [P, hfix]
    rw [← heq_set] at hx_mem
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hx_mem
    exact ⟨c, rfl⟩

private lemma exists_map_eq_of_frob_fixed {F : Type*} [Field F] [Fintype F]
    {h : MvPolynomial (Fin 2) (AlgebraicClosure F)}
    (hfix : h.map (frobAlgEquiv F).toRingHom = h) :
    ∃ h₀ : MvPolynomial (Fin 2) F, h₀.map (algebraMap F (AlgebraicClosure F)) = h := by
  classical
  have hcoeff : ∀ s : Fin 2 →₀ ℕ, h.coeff s ∈ Set.range (algebraMap F (AlgebraicClosure F)) :=
    fun s ↦ (mem_range_algebraMap_iff_frobAlgEquiv_eq (h.coeff s)).mpr <| by
      have := congrArg (fun p ↦ p.coeff s) hfix
      simpa [coeff_map] using this
  choose c hc using hcoeff
  refine ⟨∑ s ∈ h.support, monomial s (c s), ?_⟩
  ext s
  rw [coeff_map, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq]
  split_ifs with hs
  · exact hc s
  · rw [map_zero]
    exact (notMem_support_iff.mp hs).symm

private lemma affineHypersurfaceCard_le_sq_of_irreducible_not_abs {F : Type*} [Field F]
    [Fintype F] {p : MvPolynomial (Fin 2) F} (hp : Irreducible p)
    (hnot : ¬ p.IsAbsolutelyIrreducible) :
    affineHypersurfaceCard F p ≤ p.totalDegree ^ 2 := by
  classical
  set K := AlgebraicClosure F
  set pK : MvPolynomial (Fin 2) K := p.map (algebraMap F K)
  have hpK_ne : pK ≠ 0 :=
    (map_ne_zero_iff _ (map_injective _ (algebraMap F K).injective)).mpr hp.ne_zero
  set fac := UniqueFactorizationMonoid.factors pK
  -- Every irreducible factor `h` of `pK` is coprime to its Frobenius twist.
  have hfactor_bound : ∀ h ∈ fac,
      Nat.card {x : Fin 2 → F // eval (algebraMap F K ∘ x) h = 0} ≤ h.totalDegree ^ 2 := by
    intro h hh
    have hh_irr : Irreducible h := UniqueFactorizationMonoid.irreducible_of_factor h hh
    have hh_dvd : h ∣ pK := UniqueFactorizationMonoid.dvd_of_mem_factors hh
    -- Rescale `h` so some coefficient is `1`.
    have hsupp_ne : h.support.Nonempty := support_nonempty.mpr hh_irr.ne_zero
    obtain ⟨s₀, hs₀⟩ := hsupp_ne
    have hc0 : h.coeff s₀ ≠ 0 := mem_support_iff.mp hs₀
    let h₁ : MvPolynomial (Fin 2) K := C (h.coeff s₀)⁻¹ * h
    have hh₁_irr : Irreducible h₁ :=
      Associated.irreducible ⟨((inv_ne_zero hc0).isUnit.map C).unit, mul_comm h _⟩ hh_irr
    have hh₁_coeff : h₁.coeff s₀ = 1 := by
      simp [h₁, coeff_C_mul, inv_mul_cancel₀ hc0]
    have hh₁_deg : h₁.totalDegree = h.totalDegree := by
      dsimp only [h₁]
      rw [← smul_eq_C_mul, totalDegree_smul_of_ne_zero (inv_ne_zero hc0)]
    let h₂ : MvPolynomial (Fin 2) K := h₁.map (frobAlgEquiv F).toRingHom
    have hh₂_irr : Irreducible h₂ :=
      (MulEquiv.irreducible_iff (mapEquiv (Fin 2) (frobAlgEquiv F).toRingEquiv).toMulEquiv).mpr
        hh₁_irr
    have hh₂_coeff : h₂.coeff s₀ = 1 := by
      simp [h₂, coeff_map, hh₁_coeff]
    have hh₂_deg : h₂.totalDegree = h₁.totalDegree :=
      totalDegree_map_ringEquiv (frobAlgEquiv F).toRingEquiv h₁
    -- `h₁` and `h₂` are NOT associated (else `h₁` descends to `F` and divides `p`).
    have hnot_assoc : ¬ Associated h₁ h₂ := by
      rintro ⟨u, hu⟩
      have hu_C : ∃ c : K, c ≠ 0 ∧ (u : MvPolynomial (Fin 2) K) = C c := by
        have hdeg0 := (isUnit_iff_totalDegree_eq_zero u.ne_zero).mp u.isUnit
        have huc := totalDegree_eq_zero_iff_eq_C.mp hdeg0
        refine ⟨(u : MvPolynomial (Fin 2) K).coeff 0, ?_, huc⟩
        intro hc
        exact u.ne_zero (huc.trans (by rw [hc, map_zero]))
      obtain ⟨c, -, huc⟩ := hu_C
      have hc1 : c = 1 := by
        have h1 := congrArg (fun q ↦ q.coeff s₀) hu
        rw [huc, mul_comm, coeff_C_mul, hh₁_coeff, hh₂_coeff, mul_one] at h1
        exact h1
      have hfix : h₂ = h₁ := by rw [← hu, huc, hc1, map_one, mul_one]
      obtain ⟨h₀, hh₀⟩ := exists_map_eq_of_frob_fixed hfix
      have hh₁_dvd : h₁ ∣ pK := by
        have : h ∣ pK := hh_dvd
        obtain ⟨w, hw⟩ := this
        refine ⟨C (h.coeff s₀) * w, ?_⟩
        dsimp only [h₁]
        rw [hw]
        calc h * w = (C (h.coeff s₀)⁻¹ * C (h.coeff s₀)) * (h * w) := by
              rw [← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
          _ = C (h.coeff s₀)⁻¹ * h * (C (h.coeff s₀) * w) := by ring
      obtain ⟨w, hw⟩ := hh₁_dvd
      have hpK_fix : pK.map (frobAlgEquiv F).toRingHom = pK := by
        rw [map_map]
        have hcomp : (frobAlgEquiv F).toRingHom.comp (algebraMap F K) = algebraMap F K :=
          RingHom.ext fun c ↦ (frobAlgEquiv F).commutes c
        rw [hcomp]
      have hw_fix : w.map (frobAlgEquiv F).toRingHom = w := by
        have h1 : (h₁ * w).map (frobAlgEquiv F).toRingHom = h₁ * w := by rw [← hw, hpK_fix]
        rw [map_mul, show h₁.map (frobAlgEquiv F).toRingHom = h₁ from hfix] at h1
        exact mul_left_cancel₀ hh₁_irr.ne_zero h1
      obtain ⟨w₀, hw₀⟩ := exists_map_eq_of_frob_fixed hw_fix
      have hp_eq : p = h₀ * w₀ := by
        apply map_injective (algebraMap F K) (algebraMap F K).injective
        rw [map_mul, hh₀, hw₀, ← hw]
      rcases hp.isUnit_or_isUnit hp_eq with hh₀_u | hw₀_u
      · exact hh₁_irr.not_isUnit (hh₀ ▸ hh₀_u.map (map (algebraMap F K)))
      · apply hnot
        rw [isAbsolutelyIrreducible_iff]
        change Irreducible pK
        rw [hw]
        exact Associated.irreducible
          ⟨(hw₀ ▸ hw₀_u.map (map (algebraMap F K))).unit, rfl⟩ hh₁_irr
    have hrel : _root_.IsRelPrime h₁ h₂ := by
      intro d hd₁ hd₂
      by_contra hd_nu
      obtain ⟨q, hq_irr, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hd_nu
        (ne_zero_of_dvd_ne_zero hh₁_irr.ne_zero hd₁)
      have ha₁ : Associated q h₁ := hq_irr.associated_of_dvd hh₁_irr (hqd.trans hd₁)
      have ha₂ : Associated q h₂ := hq_irr.associated_of_dvd hh₂_irr (hqd.trans hd₂)
      exact hnot_assoc (ha₁.symm.trans ha₂)
    have hbez := IsRelPrime.natCard_commonAffineZeros_le K hrel
    have hinj : Function.Injective (fun x : {x : Fin 2 → F // eval (algebraMap F K ∘ x) h = 0} ↦
        (⟨algebraMap F K ∘ x.val, by
          have hx1 : eval (algebraMap F K ∘ x.val) h₁ = 0 := by
            simp [h₁, x.property]
          have hx2 : eval (algebraMap F K ∘ x.val) h₂ = 0 := by
            have hcomp : frobAlgEquiv F ∘ (algebraMap F K ∘ x.val) = algebraMap F K ∘ x.val :=
              _root_.funext fun i ↦ (frobAlgEquiv F).commutes (x.val i)
            change eval (algebraMap F K ∘ x.val) (h₁.map (frobAlgEquiv F).toRingHom) = 0
            rw [eval_map]
            have h2 : eval₂ (frobAlgEquiv F).toRingHom (algebraMap F K ∘ x.val) h₁ =
                frobAlgEquiv F (eval (algebraMap F K ∘ x.val) h₁) := by
              change eval₂ (frobAlgEquiv F).toRingHom (algebraMap F K ∘ x.val) h₁ =
                (frobAlgEquiv F).toRingHom (eval₂ (RingHom.id K) (algebraMap F K ∘ x.val) h₁)
              rw [hom_eval₂]
              congr 1
              exact hcomp.symm
            rw [h2, hx1, map_zero]
          exact ⟨by simpa [aeval_eq_eval] using hx1, by simpa [aeval_eq_eval] using hx2⟩⟩ :
          {y : Fin 2 → K // aeval y h₁ = 0 ∧ aeval y h₂ = 0})) := by
      intro x y hxy
      have hv := congrArg Subtype.val hxy
      exact Subtype.ext (_root_.funext fun i ↦
        (algebraMap F K).injective (congrFun hv i))
    have hfin_bez : Finite {y : Fin 2 → K // aeval y h₁ = 0 ∧ aeval y h₂ = 0} :=
      Set.finite_coe_iff.mpr (IsRelPrime.finite_commonAffineZeros K hrel)
    calc Nat.card {x : Fin 2 → F // eval (algebraMap F K ∘ x) h = 0}
        ≤ Nat.card {y : Fin 2 → K // aeval y h₁ = 0 ∧ aeval y h₂ = 0} :=
          Nat.card_le_card_of_injective _ hinj
      _ ≤ h₁.totalDegree * h₂.totalDegree := hbez
      _ = h.totalDegree ^ 2 := by rw [hh₂_deg, hh₁_deg, sq]
  -- Cover `V_F(p)` by the zeros of the factors in `fac`.
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hpK_ne
  have hu_ne : ∀ x : Fin 2 → F, eval (algebraMap F K ∘ x) (u : MvPolynomial (Fin 2) K) ≠ 0 := by
    intro x h0
    have h1 := congrArg (eval (algebraMap F K ∘ x)) u.mul_inv
    rw [map_mul, map_one, h0, zero_mul] at h1
    exact zero_ne_one h1
  have hcover : (affineHypersurfaceZeroFinset F p).card ≤
      (fac.map fun h ↦ Nat.card {x : Fin 2 → F // eval (algebraMap F K ∘ x) h = 0}).sum := by
    have hsub : affineHypersurfaceZeroFinset F p ⊆
        fac.toFinset.biUnion fun h ↦
          Finset.univ.filter fun x : Fin 2 → F ↦ eval (algebraMap F K ∘ x) h = 0 := by
      intro x hx
      rw [mem_affineHypersurfaceZeroFinset_iff] at hx
      have hpKx : eval (algebraMap F K ∘ x) pK = 0 := by
        rw [eval_map, ← aeval_def]
        have : aeval (algebraMap F K ∘ x) p = algebraMap F K (eval x p) := by
          rw [aeval_def]
          exact (hom_eval₂ p (RingHom.id F) (algebraMap F K) x).symm
        rw [this, hx, map_zero]
      rw [← hu, map_mul, mul_eq_zero] at hpKx
      have hprod0 : eval (algebraMap F K ∘ x) fac.prod = 0 :=
        hpKx.resolve_right (hu_ne x)
      rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at hprod0
      obtain ⟨h, hh_mem, hh_ev⟩ := Multiset.mem_map.mp hprod0
      exact Finset.mem_biUnion.mpr ⟨h, Multiset.mem_toFinset.mpr hh_mem,
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hh_ev⟩⟩
    calc (affineHypersurfaceZeroFinset F p).card
        ≤ (fac.toFinset.biUnion fun h ↦
            Finset.univ.filter fun x : Fin 2 → F ↦ eval (algebraMap F K ∘ x) h = 0).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ h ∈ fac.toFinset,
            (Finset.univ.filter fun x : Fin 2 → F ↦ eval (algebraMap F K ∘ x) h = 0).card :=
          Finset.card_biUnion_le
      _ = (fac.toFinset.val.map fun h ↦
            Nat.card {x : Fin 2 → F // eval (algebraMap F K ∘ x) h = 0}).sum := by
          rw [Finset.sum_eq_multiset_sum]
          congr 1
          refine Multiset.map_congr rfl fun h _ ↦ ?_
          rw [← Fintype.card_subtype, Fintype.card_eq_nat_card]
      _ ≤ (fac.map fun h ↦ Nat.card {x : Fin 2 → F // eval (algebraMap F K ∘ x) h = 0}).sum := by
          rw [Multiset.toFinset_val]
          obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp (Multiset.dedup_le fac)
          conv_rhs => rw [hr, Multiset.map_add, Multiset.sum_add]
          exact Nat.le_add_right _ _
  have hsum_deg : (fac.map totalDegree).sum = p.totalDegree := by
    have hprod_deg : ∀ s : Multiset (MvPolynomial (Fin 2) K),
        (∀ h ∈ s, h ≠ 0) → s.prod.totalDegree = (s.map totalDegree).sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro hne
        have ha0 : a ≠ 0 := hne a (Multiset.mem_cons_self a s)
        have hs0 : s.prod ≠ 0 := Multiset.prod_ne_zero fun h0 ↦
          hne 0 (Multiset.mem_cons_of_mem h0) rfl
        rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
          totalDegree_mul_of_isDomain ha0 hs0, ih fun h hh ↦ hne h (Multiset.mem_cons_of_mem hh)]
    have hfac_ne : ∀ h ∈ fac, h ≠ 0 := fun h hh ↦
      (UniqueFactorizationMonoid.irreducible_of_factor h hh).ne_zero
    have hu_deg : (u : MvPolynomial (Fin 2) K).totalDegree = 0 :=
      (isUnit_iff_totalDegree_eq_zero u.ne_zero).mp u.isUnit
    have hpK_deg : pK.totalDegree = p.totalDegree := totalDegree_map_algebraMap p
    rw [← hpK_deg, ← hu, totalDegree_mul_of_isDomain
      (Multiset.prod_ne_zero fun h0 ↦ hfac_ne 0 h0 rfl) u.ne_zero, hu_deg, add_zero,
      hprod_deg fac hfac_ne]
  have hsum_sq_le : ∀ s : Multiset ℕ, (s.map (· ^ 2)).sum ≤ s.sum ^ 2 := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      have : a ^ 2 + s.sum ^ 2 ≤ (a + s.sum) ^ 2 := by rw [add_sq]; omega
      omega
  have hmap_le : ∀ s : Multiset (MvPolynomial (Fin 2) K),
      (∀ h ∈ s, Nat.card {x : Fin 2 → F // eval (algebraMap F K ∘ x) h = 0} ≤ h.totalDegree ^ 2) →
      (s.map fun h ↦ Nat.card {x : Fin 2 → F // eval (algebraMap F K ∘ x) h = 0}).sum ≤
        (s.map fun h ↦ h.totalDegree ^ 2).sum := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro h
      simp only [Multiset.map_cons, Multiset.sum_cons]
      exact Nat.add_le_add (h a (Multiset.mem_cons_self a s))
        (ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx))
  rw [affineHypersurfaceCard_eq_card_zeroFinset]
  calc (affineHypersurfaceZeroFinset F p).card
      ≤ (fac.map fun h ↦ Nat.card {x : Fin 2 → F // eval (algebraMap F K ∘ x) h = 0}).sum := hcover
    _ ≤ (fac.map fun h ↦ h.totalDegree ^ 2).sum := hmap_le fac hfactor_bound
    _ = ((fac.map totalDegree).map (· ^ 2)).sum := by rw [Multiset.map_map]; rfl
    _ ≤ (fac.map totalDegree).sum ^ 2 := hsum_sq_le _
    _ = p.totalDegree ^ 2 := by rw [hsum_deg]

private lemma sum_sub_one_mul_sub_two_le (s : Multiset ℕ) (hs : ∀ d ∈ s, 1 ≤ d) :
    (s.map fun d : ℕ ↦ (((d : ℝ) - 1) * ((d : ℝ) - 2))).sum ≤
      (((s.sum : ℕ) : ℝ) - 1) * (((s.sum : ℕ) : ℝ) - 2) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add]
    have ha1 : 1 ≤ a := hs a (Multiset.mem_cons_self a s)
    have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    by_cases hs0 : s = 0
    · subst hs0; simp
    · obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero hs0
      have hs1 : (1 : ℝ) ≤ (s.sum : ℝ) := by
        have : 1 ≤ s.sum := (hs b (Multiset.mem_cons_of_mem hb)).trans (Multiset.le_sum_of_mem hb)
        exact_mod_cast this
      have hih := ih fun d hd ↦ hs d (Multiset.mem_cons_of_mem hd)
      nlinarith

private lemma sum_pow_three_le (s : Multiset ℕ) :
    (s.map fun d : ℕ ↦ (d : ℝ) ^ 3).sum ≤ ((s.sum : ℕ) : ℝ) ^ 3 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Nat.cast_add]
    have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    have hs0 : (0 : ℝ) ≤ (s.sum : ℝ) := Nat.cast_nonneg s.sum
    have hcube : ((a : ℝ) + (s.sum : ℝ)) ^ 3 =
        (a : ℝ) ^ 3 + (s.sum : ℝ) ^ 3 +
          3 * (a : ℝ) * (s.sum : ℝ) * ((a : ℝ) + (s.sum : ℝ)) := by ring
    have hnonneg : 0 ≤ 3 * (a : ℝ) * (s.sum : ℝ) * ((a : ℝ) + (s.sum : ℝ)) := by positivity
    linarith

/-- **General reducible plane curve upper bound (under standard Lean axioms)**: for every finite
field `F` and every
nonzero bivariate polynomial `g ∈ F[X_0, X_1]`, letting `k` be the number of irreducible factors
of `g` over `AlgebraicClosure F` (counted with multiplicity),
`N_F(g) ≤ k * q + (deg g - 1)(deg g - 2)√q + (deg g)³`. -/
theorem affineHypersurfaceCard_le_of_ne_zero {F : Type*} [Field F] [Fintype F]
    {g : MvPolynomial (Fin 2) F} (hg : g ≠ 0) :
    let K := AlgebraicClosure F
    let k := (UniqueFactorizationMonoid.factors (g.map (algebraMap F K))).card
    (affineHypersurfaceCard F g : ℝ) ≤
      (k : ℝ) * (Fintype.card F : ℝ) +
        ((g.totalDegree : ℝ) - 1) * ((g.totalDegree : ℝ) - 2) * Real.sqrt (Fintype.card F) +
        (g.totalDegree : ℝ) ^ 3 := by
  classical
  intro K k
  set q := Fintype.card F
  set fac := UniqueFactorizationMonoid.factors g
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hg
  have hfac_irr : ∀ p ∈ fac, Irreducible p := fun p hp ↦
    UniqueFactorizationMonoid.irreducible_of_factor p hp
  have hfac_deg_pos : ∀ p ∈ fac, 1 ≤ p.totalDegree := fun p hp ↦ by
    have hirr := hfac_irr p hp
    by_contra h0
    exact hirr.not_isUnit ((isUnit_iff_totalDegree_eq_zero hirr.ne_zero).mpr (by omega))
  -- Cover `V_F(g)` by the factors in `fac`.
  have hcover : (affineHypersurfaceCard F g : ℝ) ≤
      (fac.map fun p ↦ (affineHypersurfaceCard F p : ℝ)).sum := by
    have hu_ne : ∀ x : Fin 2 → F, eval x (u : MvPolynomial (Fin 2) F) ≠ 0 := by
      intro x h0
      have h1 := congrArg (eval x) u.mul_inv
      rw [map_mul, map_one, h0, zero_mul] at h1
      exact zero_ne_one h1
    have hsub : affineHypersurfaceZeroFinset F g ⊆
        fac.toFinset.biUnion fun p ↦ affineHypersurfaceZeroFinset F p := by
      intro x hx
      rw [mem_affineHypersurfaceZeroFinset_iff, ← hu, map_mul, mul_eq_zero] at hx
      have hprod0 : eval x fac.prod = 0 := hx.resolve_right (hu_ne x)
      rw [map_multiset_prod, Multiset.prod_eq_zero_iff] at hprod0
      obtain ⟨p, hp_mem, hp_ev⟩ := Multiset.mem_map.mp hprod0
      exact Finset.mem_biUnion.mpr ⟨p, Multiset.mem_toFinset.mpr hp_mem,
        (mem_affineHypersurfaceZeroFinset_iff p x).mpr hp_ev⟩
    have hnat : affineHypersurfaceCard F g ≤ (fac.map (affineHypersurfaceCard F)).sum := by
      rw [affineHypersurfaceCard_eq_card_zeroFinset]
      calc (affineHypersurfaceZeroFinset F g).card
          ≤ (fac.toFinset.biUnion fun p ↦ affineHypersurfaceZeroFinset F p).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ p ∈ fac.toFinset, (affineHypersurfaceZeroFinset F p).card :=
            Finset.card_biUnion_le
        _ = (fac.toFinset.val.map (affineHypersurfaceCard F)).sum := by
            rw [Finset.sum_eq_multiset_sum]
            congr 1
            exact Multiset.map_congr rfl fun p _ ↦ card_affineHypersurfaceZeroFinset F p
        _ ≤ (fac.map (affineHypersurfaceCard F)).sum := by
            rw [Multiset.toFinset_val]
            obtain ⟨r, hr⟩ := Multiset.le_iff_exists_add.mp (Multiset.dedup_le fac)
            conv_rhs => rw [hr, Multiset.map_add, Multiset.sum_add]
            exact Nat.le_add_right _ _
    simpa [Nat.cast_multiset_sum] using (Nat.cast_le (α := ℝ)).mpr hnat
  -- Bound each irreducible factor `p ∈ fac`.
  have hterm : ∀ p ∈ fac, (affineHypersurfaceCard F p : ℝ) ≤
      (if p.IsAbsolutelyIrreducible then (q : ℝ) else 0) +
        ((p.totalDegree : ℝ) - 1) * ((p.totalDegree : ℝ) - 2) * Real.sqrt (q : ℝ) +
        (p.totalDegree : ℝ) ^ 3 := by
    intro p hp
    have hd1 : (1 : ℝ) ≤ (p.totalDegree : ℝ) := by exact_mod_cast hfac_deg_pos p hp
    by_cases habs : p.IsAbsolutelyIrreducible
    · simp only [habs, ↓reduceIte]
      have h1 := abs_affineHypersurfaceCard_sub_card_le_of_isAbsolutelyIrreducible habs
      have h2 := (abs_le.mp h1).2
      linarith
    · simp only [habs, ↓reduceIte, zero_add]
      have hsq : (affineHypersurfaceCard F p : ℝ) ≤ (p.totalDegree : ℝ) ^ 2 := by
        exact_mod_cast affineHypersurfaceCard_le_sq_of_irreducible_not_abs (hfac_irr p hp) habs
      have hnonneg_g : 0 ≤ ((p.totalDegree : ℝ) - 1) * ((p.totalDegree : ℝ) - 2) := by
        rcases eq_or_lt_of_le (hfac_deg_pos p hp) with h1 | h2
        · rw [← h1]; norm_num
        · have hd2 : (2 : ℝ) ≤ (p.totalDegree : ℝ) := by exact_mod_cast h2
          nlinarith
      have hsq_le_cube : (p.totalDegree : ℝ) ^ 2 ≤ (p.totalDegree : ℝ) ^ 3 := by nlinarith
      have hsqrt_nonneg : 0 ≤ ((p.totalDegree : ℝ) - 1) * ((p.totalDegree : ℝ) - 2) *
          Real.sqrt (q : ℝ) := mul_nonneg hnonneg_g (Real.sqrt_nonneg _)
      linarith
  -- Total degree of `g` equals sum of degrees of factors in `fac`.
  have hdeg_sum : (fac.map totalDegree).sum = g.totalDegree := by
    have hprod_deg : ∀ s : Multiset (MvPolynomial (Fin 2) F),
        (∀ p ∈ s, p ≠ 0) → s.prod.totalDegree = (s.map totalDegree).sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro hne
        have ha0 : a ≠ 0 := hne a (Multiset.mem_cons_self a s)
        have hs0 : s.prod ≠ 0 := Multiset.prod_ne_zero fun h0 ↦
          hne 0 (Multiset.mem_cons_of_mem h0) rfl
        rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons,
          totalDegree_mul_of_isDomain ha0 hs0, ih fun p hp ↦ hne p (Multiset.mem_cons_of_mem hp)]
    have hu_deg : (u : MvPolynomial (Fin 2) F).totalDegree = 0 :=
      (isUnit_iff_totalDegree_eq_zero u.ne_zero).mp u.isUnit
    rw [← hu, totalDegree_mul_of_isDomain
      (Multiset.prod_ne_zero fun h0 ↦ (hfac_irr 0 h0).ne_zero rfl) u.ne_zero, hu_deg, add_zero,
      hprod_deg fac fun p hp ↦ (hfac_irr p hp).ne_zero]
  -- Number of factors over `F` is at most `k` (number of factors over `K`).
  have hcard_le_k : fac.card ≤ k := by
    have hmul : ∀ s : Multiset (MvPolynomial (Fin 2) F), (∀ p ∈ s, Irreducible p) →
        s.card ≤
          (UniqueFactorizationMonoid.factors (s.prod.map (algebraMap F K))).card := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro hirr
        have ha_irr : Irreducible a := hirr a (Multiset.mem_cons_self a s)
        have hs_irr : ∀ p ∈ s, Irreducible p := fun p hp ↦ hirr p (Multiset.mem_cons_of_mem hp)
        have haK_ne : a.map (algebraMap F K) ≠ 0 :=
          (map_ne_zero_iff _ (map_injective _ (algebraMap F K).injective)).mpr ha_irr.ne_zero
        have hsK_ne : s.prod.map (algebraMap F K) ≠ 0 :=
          (map_ne_zero_iff _ (map_injective _ (algebraMap F K).injective)).mpr
            (Multiset.prod_ne_zero fun h0 ↦ (hs_irr 0 h0).ne_zero rfl)
        have hrel_mul := UniqueFactorizationMonoid.factors_mul haK_ne hsK_ne
        rw [Multiset.prod_cons, map_mul, Multiset.card_eq_card_of_rel hrel_mul,
          Multiset.card_add, Multiset.card_cons]
        have ha_pos : 1 ≤ (UniqueFactorizationMonoid.factors (a.map (algebraMap F K))).card := by
          by_contra h0
          have hempty : UniqueFactorizationMonoid.factors (a.map (algebraMap F K)) = 0 :=
            Multiset.card_eq_zero.mp (by omega)
          have hunit : IsUnit (a.map (algebraMap F K)) := by
            have := UniqueFactorizationMonoid.factors_prod haK_ne
            rw [hempty, Multiset.prod_zero] at this
            exact associated_one_iff_isUnit.mp this.symm
          have hdeg0 : a.totalDegree = 0 := by
            rw [← totalDegree_map_algebraMap (K := K) a]
            exact (isUnit_iff_totalDegree_eq_zero haK_ne).mp hunit
          exact ha_irr.not_isUnit ((isUnit_iff_totalDegree_eq_zero ha_irr.ne_zero).mpr hdeg0)
        have hih := ih hs_irr
        omega
    have hgK_assoc : Associated (fac.prod.map (algebraMap F K)) (g.map (algebraMap F K)) := by
      refine ⟨(u.map (map (algebraMap F K)).toMonoidHom), ?_⟩
      change fac.prod.map (algebraMap F K) * (u : MvPolynomial (Fin 2) F).map (algebraMap F K) = _
      rw [← map_mul, hu]
    have hfac_eq :=
      Multiset.card_eq_card_of_rel (UniqueFactorizationMonoid.factors_rel_of_associated hgK_assoc)
    simpa only [k, ← hfac_eq] using hmul fac hfac_irr
  -- Sum the factor bounds.
  have hsum_step : (fac.map fun p ↦ (affineHypersurfaceCard F p : ℝ)).sum ≤
      (fac.map fun p ↦ if p.IsAbsolutelyIrreducible then (q : ℝ) else 0).sum +
        ((fac.map fun p ↦ ((p.totalDegree : ℝ) - 1) * ((p.totalDegree : ℝ) - 2)).sum) *
          Real.sqrt (q : ℝ) +
        (fac.map fun p ↦ (p.totalDegree : ℝ) ^ 3).sum := by
    have hsplit : ∀ s : Multiset (MvPolynomial (Fin 2) F),
        (∀ p ∈ s, (affineHypersurfaceCard F p : ℝ) ≤
          (if p.IsAbsolutelyIrreducible then (q : ℝ) else 0) +
            ((p.totalDegree : ℝ) - 1) * ((p.totalDegree : ℝ) - 2) * Real.sqrt (q : ℝ) +
            (p.totalDegree : ℝ) ^ 3) →
        (s.map fun p ↦ (affineHypersurfaceCard F p : ℝ)).sum ≤
          (s.map fun p ↦ if p.IsAbsolutelyIrreducible then (q : ℝ) else 0).sum +
            ((s.map fun p ↦ ((p.totalDegree : ℝ) - 1) * ((p.totalDegree : ℝ) - 2)).sum) *
              Real.sqrt (q : ℝ) +
            (s.map fun p ↦ (p.totalDegree : ℝ) ^ 3).sum := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons a s ih =>
        intro h
        simp only [Multiset.map_cons, Multiset.sum_cons]
        have ha := h a (Multiset.mem_cons_self a s)
        have hs := ih fun p hp ↦ h p (Multiset.mem_cons_of_mem hp)
        linarith
    exact hsplit fac hterm
  have hfirst_le : (fac.map fun p ↦ if p.IsAbsolutelyIrreducible then (q : ℝ) else 0).sum ≤
      (k : ℝ) * (q : ℝ) := by
    have hle_fac : ∀ s : Multiset (MvPolynomial (Fin 2) F),
        (s.map fun p ↦ if p.IsAbsolutelyIrreducible then (q : ℝ) else 0).sum ≤
          (s.card : ℝ) * (q : ℝ) := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
          Nat.cast_one]
        have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
        split_ifs <;> linarith
    exact (hle_fac fac).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le_k)
      (Nat.cast_nonneg q))
  have hsecond_le : (fac.map fun p ↦ ((p.totalDegree : ℝ) - 1) * ((p.totalDegree : ℝ) - 2)).sum ≤
      ((g.totalDegree : ℝ) - 1) * ((g.totalDegree : ℝ) - 2) := by
    have h1 := sum_sub_one_mul_sub_two_le (fac.map totalDegree) fun d hd ↦ by
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp hd
      exact hfac_deg_pos p hp
    rw [Multiset.map_map, hdeg_sum] at h1
    exact h1
  have hthird_le : (fac.map fun p ↦ (p.totalDegree : ℝ) ^ 3).sum ≤ (g.totalDegree : ℝ) ^ 3 := by
    have h1 := sum_pow_three_le (fac.map totalDegree)
    rw [Multiset.map_map, hdeg_sum] at h1
    exact h1
  have hmul_sqrt := mul_le_mul_of_nonneg_right hsecond_le (Real.sqrt_nonneg (q : ℝ))
  linarith

end ReduciblePlaneCurve

end MvPolynomial
