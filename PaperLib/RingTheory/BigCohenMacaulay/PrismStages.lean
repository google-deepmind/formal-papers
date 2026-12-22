module

public import PaperLib.RingTheory.BigCohenMacaulay.DeltaPrism

import Mathlib.RingTheory.AdjoinRoot

/-!
# Nilpotent Basis Lifting and Freeness of Prismatic Stages

This module proves that each finite-level prismatic stage ring
`PrismStage ξ gLift k := MvPolynomial ℕ (S₀ ⧸ (ξ₀ ^ k)) ⧸ (Em_n)` is a free module over
`S₀ ⧸ (ξ₀ ^ k)` with a common monomial basis `InfExp p`, via a nilpotent Koszul-syzygy
basis-lifting induction.

## Main declarations

- `DirectSummand.nilpotent_basis_bijective`: nilpotent basis lifting for triangular equations.
- `DirectSummand.PrismStage`: the `k`-th mod-`ξ₀^k` prismatic quotient stage.
- `DirectSummand.prismStageBasisMap_bijective`: freeness of every `PrismStage ξ gLift k`.
-/

@[expose] public section

open Ideal MvPolynomial

universe u

namespace DirectSummand

/-! ### Section 3: Nilpotent Basis Lifting and Freeness of Stages `B_k` -/

section NilpotentBasis

variable {p : ℕ} [Fact p.Prime]

/-- Standard finite exponent type `Fin n → Fin p` for the monomial basis of `Q_n`. -/
abbrev FinExp (p n : ℕ) := Fin n → Fin p

/-- The monomial `∏ i, X i ^ (e i : ℕ)` in `MvPolynomial (Fin n) R`. -/
noncomputable def finMonomial {R : Type*} [CommRing R] {n : ℕ} (e : FinExp p n) :
    MvPolynomial (Fin n) R :=
  ∏ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) R) ^ (e i : ℕ)

private lemma vars_X_mem_eq {σ R : Type*} [CommRing R] {i j : σ}
    (h : j ∈ (MvPolynomial.X i : MvPolynomial σ R).vars) : j = i := by
  classical
  obtain ⟨d, hd, hjd⟩ := (MvPolynomial.mem_vars_iff_mem_support j).mp h
  rw [MvPolynomial.X, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hd
  split_ifs at hd with h1
  · subst h1
    rw [Finsupp.mem_support_iff, Finsupp.single_apply] at hjd
    split_ifs at hjd with h2
    · exact h2
    · exact (hjd rfl).elim
  · exact (hd rfl).elim

/-- Base case (`t = 0`): triangular monic-up-to-unit equations `q_i = u_i X_i ^ p + c_i` give
a free quotient with basis `finMonomial` and form a regular sequence in `MvPolynomial (Fin n) R`. -/
private lemma triangular_basis_and_regular {R : Type u} [CommRing R] :
    ∀ (n : ℕ) (q : Fin n → MvPolynomial (Fin n) R),
      (∀ i : Fin n, ∃ (u : Rˣ) (c : MvPolynomial (Fin n) R),
        (∀ j ∈ c.vars, j < i) ∧ q i = MvPolynomial.C (u : R) * MvPolynomial.X i ^ p + c) →
      let I : Ideal (MvPolynomial (Fin n) R) := Ideal.span (Set.range q)
      let Φ : (FinExp p n → R) →ₗ[R] MvPolynomial (Fin n) R ⧸ I :=
        { toFun := fun a ↦ ∑ e : FinExp p n,
            a e • Ideal.Quotient.mk I (finMonomial (p := p) e)
          map_add' := fun a b ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
          map_smul' := fun r a ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, mul_smul] }
      Function.Bijective Φ ∧
      (∀ (i : Fin n) (f : MvPolynomial (Fin n) R),
        f * q i ∈ Ideal.span (Set.range fun j : Fin i.val ↦ q ⟨j.val, j.isLt.trans i.isLt⟩) →
        f ∈ Ideal.span (Set.range fun j : Fin i.val ↦ q ⟨j.val, j.isLt.trans i.isLt⟩))
  | 0, q, _ => by
    dsimp only
    have hI : Ideal.span (Set.range q) = ⊥ := by
      rw [Set.range_eq_empty_iff.mpr inferInstance, Ideal.span_empty]
    refine ⟨⟨fun a b hab ↦ funext fun e ↦ ?_, fun y ↦ ?_⟩, fun i ↦ Fin.elim0 i⟩
    · have he : e = Fin.elim0 := funext fun i ↦ Fin.elim0 i
      subst he
      have h1 : Ideal.Quotient.mk (Ideal.span (Set.range q))
          (MvPolynomial.C (a Fin.elim0)) =
          Ideal.Quotient.mk (Ideal.span (Set.range q)) (MvPolynomial.C (b Fin.elim0)) := by
        have hsum : ∀ x : FinExp p 0 → R,
            (∑ e' : FinExp p 0, x e' • Ideal.Quotient.mk (Ideal.span (Set.range q))
              (finMonomial (p := p) e')) =
            Ideal.Quotient.mk (Ideal.span (Set.range q)) (MvPolynomial.C (x Fin.elim0)) := by
          intro x
          rw [Fintype.sum_unique]
          simp only [finMonomial, Finset.univ_eq_empty, Finset.prod_empty, map_one,
            Algebra.smul_def, mul_one]
          rfl
        change (∑ e' : FinExp p 0, a e' • Ideal.Quotient.mk (Ideal.span (Set.range q))
            (finMonomial (p := p) e')) =
          ∑ e' : FinExp p 0, b e' • Ideal.Quotient.mk (Ideal.span (Set.range q))
            (finMonomial (p := p) e') at hab
        rw [hsum, hsum] at hab
        exact hab
      rw [← sub_eq_zero, ← map_sub, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, hI,
        Ideal.mem_bot] at h1
      exact sub_eq_zero.mp (MvPolynomial.C_injective _ _ (by simpa using h1))
    · obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
      let r : R := f.coeff 0
      have hf : f = MvPolynomial.C r := by
        simpa [r] using (MvPolynomial.isEmptyAlgEquiv R (Fin 0)).symm_apply_apply f |>.symm
      refine ⟨fun _ ↦ r, ?_⟩
      change (∑ e' : FinExp p 0, r • Ideal.Quotient.mk (Ideal.span (Set.range q))
        (finMonomial (p := p) e')) = _
      rw [Fintype.sum_unique]
      simp only [finMonomial, Finset.univ_eq_empty, Finset.prod_empty, map_one,
        Algebra.smul_def, mul_one, hf]
      rfl
  | n + 1, q, hq => by
    rcases subsingleton_or_nontrivial R with hsub | hnt
    · exact ⟨⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun y ↦ ⟨0, Subsingleton.elim _ _⟩⟩,
        fun i f _ ↦ by
          rw [Subsingleton.elim f 0]
          exact Ideal.zero_mem _⟩
    -- Split `MvPolynomial (Fin (n + 1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin n) R)`
    let equivVar : Fin (n + 1) ≃ Option (Fin n) :=
      { toFun := Fin.lastCases none some
        invFun := Option.elim' (Fin.last n) Fin.castSucc
        left_inv := fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i
        right_inv := fun o ↦ by cases o <;> simp }
    let ePoly : MvPolynomial (Fin (n + 1)) R ≃ₐ[R] Polynomial (MvPolynomial (Fin n) R) :=
      (MvPolynomial.renameEquiv R equivVar).trans (MvPolynomial.optionEquivLeft R (Fin n))
    have hePoly_X_last : ePoly (MvPolynomial.X (Fin.last n)) = Polynomial.X := by
      simp [ePoly, equivVar]
    have hePoly_X_cast (j : Fin n) :
        ePoly (MvPolynomial.X j.castSucc) = Polynomial.C (MvPolynomial.X j) := by
      simp [ePoly, equivVar]
    have hePoly_C (r : R) : ePoly (MvPolynomial.C r) = Polynomial.C (MvPolynomial.C r) := by
      simp [ePoly]
    -- Helper: any `f` with `vars ⊆ {j | j < Fin.last n}` lies in `Polynomial.C _`
    have hcoeff_of_lt : ∀ f : MvPolynomial (Fin (n + 1)) R,
        (∀ j ∈ f.vars, j < Fin.last n) →
        ∃ f' : MvPolynomial (Fin n) R,
          ePoly f = Polynomial.C f' ∧
          (∀ k : Fin n, k ∈ f'.vars → k.castSucc ∈ f.vars) := by
      intro f hf
      let ev : MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin n) R :=
        MvPolynomial.aeval (Fin.lastCases (motive := fun _ ↦ MvPolynomial (Fin n) R)
          0 MvPolynomial.X)
      have hev_eq : ePoly f = Polynomial.C (ev f) := by
        rw [f.as_sum, map_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [MvPolynomial.monomial_eq, map_mul, map_mul, map_mul, hePoly_C,
          MvPolynomial.aeval_C]
        congr 1
        rw [Finsupp.prod, map_prod, map_prod, map_prod]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        have hjlt : j < Fin.last n :=
          hf j ((MvPolynomial.mem_vars_iff_mem_support _).mpr ⟨m, hm, hj⟩)
        obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr (ne_of_lt hjlt)
        rw [map_pow, map_pow, map_pow, hePoly_X_cast, MvPolynomial.aeval_X,
          Fin.lastCases_castSucc]
      refine ⟨ev f, hev_eq, fun k hk ↦ ?_⟩
      -- If `k ∉ (f.vars).preimage castSucc`, then `ev f` doesn't involve `k`
      by_contra hnot
      have hev_sub : (ev f).vars ⊆ (f.vars).biUnion
          (fun j ↦ (Fin.lastCases (motive := fun _ ↦ MvPolynomial (Fin n) R)
            0 MvPolynomial.X j).vars) := by
        nth_rw 1 [f.as_sum]
        rw [map_sum]
        refine (MvPolynomial.vars_sum_subset _ _).trans ?_
        rw [Finset.biUnion_subset]
        intro m hm
        rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.aeval_C]
        refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset (by simp) ?_)
        rw [Finsupp.prod, map_prod]
        intro x hx
        obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_prod _ hx)
        rw [map_pow, MvPolynomial.aeval_X] at hxj
        exact Finset.mem_biUnion.mpr
          ⟨j, (MvPolynomial.mem_vars_iff_mem_support _).mpr ⟨m, hm, hj⟩,
            MvPolynomial.vars_pow _ _ hxj⟩
      obtain ⟨j, hjf, hjk⟩ := Finset.mem_biUnion.mp (hev_sub hk)
      refine Fin.lastCases ?_ (fun j' ↦ ?_) j hjf hjk
      · intro _ h0; simp at h0
      · intro hj'f hj'k
        rw [Fin.lastCases_castSucc] at hj'k
        have hkj : k = j' := vars_X_mem_eq hj'k
        subst hkj
        exact hnot hj'f
    -- Extract lower polynomials `q' : Fin n → MvPolynomial (Fin n) R`
    have hq_lower : ∀ i : Fin n, ∃ q'i : MvPolynomial (Fin n) R,
        ePoly (q i.castSucc) = Polynomial.C q'i ∧
        (∃ (u : Rˣ) (c : MvPolynomial (Fin n) R),
          (∀ j ∈ c.vars, j < i) ∧ q'i = MvPolynomial.C (u : R) * MvPolynomial.X i ^ p + c) := by
      intro i
      obtain ⟨u, c, hc_vars, hqi⟩ := hq i.castSucc
      obtain ⟨c', hc'_eq, hc'_vars⟩ := hcoeff_of_lt c fun j hj ↦
        (hc_vars j hj).trans (Fin.castSucc_lt_last i)
      refine ⟨MvPolynomial.C (u : R) * MvPolynomial.X i ^ p + c', ?_, u, c', ?_, rfl⟩
      · rw [hqi, map_add, map_mul, map_pow, hePoly_C, hePoly_X_cast, hc'_eq]
        simp
      · intro j hj
        exact Fin.castSucc_lt_castSucc_iff.mp (hc_vars j.castSucc (hc'_vars j hj))
    choose q' hq'_eq hq'_form using hq_lower
    obtain ⟨u_last, c_last, hc_last_vars, hq_last⟩ := hq (Fin.last n)
    obtain ⟨c'_last, hc'_last_eq, _⟩ := hcoeff_of_lt c_last hc_last_vars
    have hIH := triangular_basis_and_regular n q' hq'_form
    dsimp only at hIH
    let I' : Ideal (MvPolynomial (Fin n) R) := Ideal.span (Set.range q')
    let Q' := MvPolynomial (Fin n) R ⧸ I'
    have hntQ' : Nontrivial Q' := by
      let e0 : FinExp p n := fun _ ↦ ⟨0, (Fact.out : p.Prime).pos⟩
      have hntF : Nontrivial (FinExp p n → R) := by
        obtain ⟨a, b, hab⟩ := hnt
        exact ⟨fun _ ↦ a, fun _ ↦ b, fun h ↦ hab (congrFun h e0)⟩
      exact (Equiv.ofBijective _ hIH.1).symm.nontrivial
    let I : Ideal (MvPolynomial (Fin (n + 1)) R) := Ideal.span (Set.range q)
    let I_prev : Ideal (MvPolynomial (Fin (n + 1)) R) :=
      Ideal.span (Set.range fun j : Fin n ↦ q j.castSucc)
    -- Step 1: identify `MvPolynomial (Fin (n+1)) R ⧸ I_prev ≃ₐ[R] Polynomial Q'`
    let πPoly : MvPolynomial (Fin (n + 1)) R →+* Polynomial Q' :=
      (Polynomial.mapRingHom (Ideal.Quotient.mk I')).comp ePoly.toRingHom
    have hπPoly_surj : Function.Surjective πPoly :=
      (Polynomial.map_surjective _ Ideal.Quotient.mk_surjective).comp ePoly.surjective
    have hπPoly_ker : RingHom.ker πPoly = I_prev := by
      apply le_antisymm
      · intro f hf
        rw [RingHom.mem_ker] at hf
        change Polynomial.mapRingHom (Ideal.Quotient.mk I') (ePoly f) = 0 at hf
        -- Every coefficient of `ePoly f` is in `I'`
        have hcoeff : ∀ k : ℕ, (ePoly f).coeff k ∈ I' := fun k ↦ by
          have hk := congrArg (fun g : Polynomial Q' ↦ g.coeff k) hf
          rw [Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_zero,
            Ideal.Quotient.eq_zero_iff_mem] at hk
          exact hk
        -- Write `ePoly f = ∑ k ∈ support, C (coeff k) * X ^ k`
        have hf_eq : f = ∑ k ∈ (ePoly f).support,
            ePoly.symm (Polynomial.C ((ePoly f).coeff k)) * MvPolynomial.X (Fin.last n) ^ k := by
          apply ePoly.injective
          rw [map_sum]
          conv_lhs => rw [(ePoly f).as_sum_support_C_mul_X_pow]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_mul, map_pow, ePoly.apply_symm_apply, hePoly_X_last]
        rw [hf_eq]
        refine Ideal.sum_mem I_prev fun k _ ↦ Ideal.mul_mem_right _ I_prev ?_
        -- `ePoly.symm (C r) ∈ I_prev` whenever `r ∈ I'`
        have hmem_prev : ∀ r ∈ I', ePoly.symm (Polynomial.C r) ∈ I_prev := by
          intro r hr
          refine Submodule.span_induction (p := fun r _ ↦ ePoly.symm (Polynomial.C r) ∈ I_prev)
            ?_ (by simp) (fun a b _ _ ha hb ↦ by rw [map_add, map_add]; exact I_prev.add_mem ha hb)
            (fun a b _ hb ↦ by
              rw [smul_eq_mul, map_mul, map_mul]; exact I_prev.mul_mem_left _ hb) hr
          rintro _ ⟨i, rfl⟩
          rw [← hq'_eq i, ePoly.symm_apply_apply]
          exact Ideal.subset_span ⟨i, rfl⟩
        exact hmem_prev _ (hcoeff k)
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker]
        change Polynomial.mapRingHom (Ideal.Quotient.mk I') (ePoly (q i.castSucc)) = 0
        rw [hq'_eq i, Polynomial.coe_mapRingHom, Polynomial.map_C]
        have hi : Ideal.Quotient.mk I' (q' i) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
        rw [hi, map_zero]
    -- Step 2: image of `q (Fin.last n)` in `Polynomial Q'` is a unit times a monic polynomial `g`
    let g : Polynomial Q' :=
      Polynomial.X ^ p +
        Polynomial.C (Ideal.Quotient.mk I' (MvPolynomial.C (↑u_last⁻¹ : R) * c'_last))
    have hg_monic : g.Monic := by
      have hp_pos : 0 < p := (Fact.out : p.Prime).pos
      exact Polynomial.monic_X_pow_add (lt_of_le_of_lt Polynomial.degree_C_le
        (by exact_mod_cast hp_pos))
    have hg_natDeg : g.natDegree = p := by
      have hp_pos : 0 < p := (Fact.out : p.Prime).pos
      rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
      · exact Polynomial.natDegree_X_pow p
      · rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; exact hp_pos
    have hπ_last : πPoly (q (Fin.last n)) =
        Polynomial.C (algebraMap R Q' (u_last : R)) * g := by
      change Polynomial.mapRingHom (Ideal.Quotient.mk I') (ePoly (q (Fin.last n))) = _
      rw [hq_last, map_add, map_mul, map_pow, hePoly_C, hePoly_X_last, hc'_last_eq]
      rw [Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_C, Polynomial.map_X]
      dsimp only [g]
      rw [mul_add, ← Polynomial.C_mul]
      congr 1
      change Polynomial.C (Ideal.Quotient.mk I' c'_last) =
        Polynomial.C (Ideal.Quotient.mk I' (MvPolynomial.C (u_last : R)) *
          Ideal.Quotient.mk I' (MvPolynomial.C (↑u_last⁻¹ : R) * c'_last))
      rw [← map_mul, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
    -- Step 3: `I = πPoly.comap (Ideal.span {g})`, so quotient ≃+* `AdjoinRoot g`
    let πQ : MvPolynomial (Fin (n + 1)) R →+* AdjoinRoot g :=
      (Ideal.Quotient.mk (Ideal.span {g})).comp πPoly
    have hπQ_surj : Function.Surjective πQ := Ideal.Quotient.mk_surjective.comp hπPoly_surj
    have hπQ_ker : RingHom.ker πQ = I := by
      apply le_antisymm
      · intro f hf
        change Ideal.Quotient.mk (Ideal.span {g}) (πPoly f) = 0 at hf
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hf
        obtain ⟨h, hh⟩ := hf
        obtain ⟨h₀, hh₀⟩ := hπPoly_surj h
        have hdiff : f - h₀ * MvPolynomial.C (↑u_last⁻¹ : R) * q (Fin.last n) ∈
            RingHom.ker πPoly := by
          rw [RingHom.mem_ker, map_sub, map_mul, map_mul, hh, hh₀, hπ_last]
          have hu_inv : πPoly (MvPolynomial.C (↑u_last⁻¹ : R)) *
              Polynomial.C (algebraMap R Q' (u_last : R)) = 1 := by
            change Polynomial.mapRingHom (Ideal.Quotient.mk I')
                (ePoly (MvPolynomial.C (↑u_last⁻¹ : R))) *
              Polynomial.C (Ideal.Quotient.mk I' (MvPolynomial.C (u_last : R))) = 1
            rw [hePoly_C, Polynomial.coe_mapRingHom, Polynomial.map_C, ← Polynomial.C_mul,
              ← map_mul, ← map_mul, Units.inv_mul, map_one, map_one, map_one]
          linear_combination -h * g * hu_inv
        rw [hπPoly_ker] at hdiff
        have hle : I_prev ≤ I := Ideal.span_mono fun x hx ↦ by
          obtain ⟨i, rfl⟩ := hx; exact ⟨i.castSucc, rfl⟩
        have hmem_last : h₀ * MvPolynomial.C (↑u_last⁻¹ : R) * q (Fin.last n) ∈ I :=
          Ideal.mul_mem_left I _ (Ideal.subset_span ⟨Fin.last n, rfl⟩)
        have := I.add_mem (hle hdiff) hmem_last
        simpa using this
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        change Ideal.Quotient.mk (Ideal.span {g}) (πPoly (q i)) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rw [hπ_last]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
        · have hj : q j.castSucc ∈ RingHom.ker πPoly := by
            rw [hπPoly_ker]; exact Ideal.subset_span ⟨j, rfl⟩
          rw [RingHom.mem_ker.mp hj]; exact Ideal.zero_mem _
    let eQ : MvPolynomial (Fin (n + 1)) R ⧸ I ≃+* AdjoinRoot g :=
      (Ideal.quotEquivOfEq hπQ_ker.symm).trans (RingHom.quotientKerEquivOfSurjective hπQ_surj)
    have heQ_mk (f : MvPolynomial (Fin (n + 1)) R) : eQ (Ideal.Quotient.mk I f) = πQ f := rfl
    -- Step 4: prove `Φ` is bijective by composing `PowerBasis` of `AdjoinRoot g` with `hIH.1`
    have hbi : Function.Bijective
        (fun a : FinExp p (n + 1) → R ↦
          ∑ e : FinExp p (n + 1), a e • Ideal.Quotient.mk I (finMonomial (p := p) e)) := by
      let pb := AdjoinRoot.powerBasis' hg_monic
      have hdim : pb.dim = p := hg_natDeg
      -- Express `eQ ∘ Φ` via the power basis `pb.basis` over `Q'` and `hIH.1` over `R`
      let splitExp : FinExp p (n + 1) ≃ FinExp p n × Fin p :=
        { toFun := fun e ↦ (fun j ↦ e j.castSucc, e (Fin.last n))
          invFun := fun ⟨e', d⟩ ↦ Fin.lastCases d e'
          left_inv := fun e ↦ funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i
          right_inv := fun ⟨e', d⟩ ↦ Prod.ext (funext fun _ ↦ by simp) (by simp) }
      let Φ' : (FinExp p n → R) ≃ Q' := Equiv.ofBijective _ hIH.1
      let eCoeff : (FinExp p (n + 1) → R) ≃ (Fin pb.dim → Q') :=
        (Equiv.arrowCongr splitExp (Equiv.refl R)).trans <|
        (Equiv.curry (FinExp p n) (Fin p) R).trans <|
        { toFun := fun f k ↦ Φ' (fun e' ↦ f e' (Fin.cast hdim k))
          invFun := fun h e' d ↦ Φ'.symm (h (Fin.cast hdim.symm d)) e'
          left_inv := fun f ↦ funext fun e' ↦ funext fun d ↦ by
            simp only [Equiv.symm_apply_apply]
            congr 1
          right_inv := fun h ↦ funext fun k ↦ by
            dsimp only
            have : (fun e' ↦ Φ'.symm (h (Fin.cast hdim.symm (Fin.cast hdim k))) e') =
                Φ'.symm (h k) := funext fun e' ↦ by simp
            rw [this, Equiv.apply_symm_apply] }
      let eAdjoin : (Fin pb.dim → Q') ≃ AdjoinRoot g :=
        (Finsupp.linearEquivFunOnFinite Q' Q' (Fin pb.dim)).symm.toEquiv.trans
          pb.basis.repr.symm.toEquiv
      have hcomm : ∀ a : FinExp p (n + 1) → R,
          eQ (∑ e : FinExp p (n + 1), a e • Ideal.Quotient.mk I (finMonomial (p := p) e)) =
            eAdjoin (eCoeff a) := by
        intro a
        rw [map_sum]
        have hterm : ∀ e : FinExp p (n + 1),
            eQ (a e • Ideal.Quotient.mk I (finMonomial (p := p) e)) =
              (Ideal.Quotient.mk I' (MvPolynomial.C (a e) *
                finMonomial (p := p) (fun j : Fin n ↦ e j.castSucc))) •
                pb.gen ^ (e (Fin.last n) : ℕ) := by
          intro e
          rw [Algebra.smul_def, map_mul, heQ_mk]
          change πQ (MvPolynomial.C (a e)) * πQ (finMonomial (p := p) e) = _
          rw [finMonomial, Fin.prod_univ_castSucc, map_mul, map_prod, map_pow]
          have hlast : πQ (MvPolynomial.X (Fin.last n)) = pb.gen := by
            change Ideal.Quotient.mk (Ideal.span {g})
                (Polynomial.mapRingHom (Ideal.Quotient.mk I')
                  (ePoly (MvPolynomial.X (Fin.last n)))) =
              AdjoinRoot.root g
            rw [hePoly_X_last, Polynomial.coe_mapRingHom, Polynomial.map_X]
            rfl
          have hcast (j : Fin n) : πQ (MvPolynomial.X j.castSucc) =
              AdjoinRoot.of g (Ideal.Quotient.mk I' (MvPolynomial.X j)) := by
            change Ideal.Quotient.mk (Ideal.span {g})
                (Polynomial.mapRingHom (Ideal.Quotient.mk I')
                  (ePoly (MvPolynomial.X j.castSucc))) =
              Ideal.Quotient.mk (Ideal.span {g})
                (Polynomial.C (Ideal.Quotient.mk I' (MvPolynomial.X j)))
            rw [hePoly_X_cast, Polynomial.coe_mapRingHom, Polynomial.map_C]
          have hC : πQ (MvPolynomial.C (a e)) =
              AdjoinRoot.of g (Ideal.Quotient.mk I' (MvPolynomial.C (a e))) := by
            change Ideal.Quotient.mk (Ideal.span {g})
                (Polynomial.mapRingHom (Ideal.Quotient.mk I') (ePoly (MvPolynomial.C (a e)))) = _
            rw [hePoly_C, Polynomial.coe_mapRingHom, Polynomial.map_C]
            rfl
          rw [← mul_assoc]
          simp_rw [map_pow, hcast, hlast, hC, ← map_pow, ← map_prod, ← map_mul]
          rw [Algebra.smul_def]
          rfl
        simp_rw [hterm]
        -- Reindex sum over `FinExp p (n+1)` as double sum over `Fin pb.dim` and `FinExp p n`
        rw [← Equiv.sum_comp splitExp.symm, Fintype.sum_prod_type_right]
        have hreindex : ∀ d : Fin p,
            ∑ e' : FinExp p n,
              Ideal.Quotient.mk I' (MvPolynomial.C (a (splitExp.symm (e', d))) *
                finMonomial (p := p) (fun j : Fin n ↦ (splitExp.symm (e', d)) j.castSucc)) •
                pb.gen ^ ((splitExp.symm (e', d)) (Fin.last n) : ℕ) =
            (Φ' fun e' ↦ a (splitExp.symm (e', d))) • pb.gen ^ (d : ℕ) := by
          intro d
          have hsplit2 (e' : FinExp p n) : (splitExp.symm (e', d)) (Fin.last n) = d := by
            simp [splitExp]
          simp_rw [hsplit2]
          rw [← Finset.sum_smul]
          congr 1
          change _ = ∑ e' : FinExp p n,
            a (splitExp.symm (e', d)) • Ideal.Quotient.mk I' (finMonomial (p := p) e')
          refine Finset.sum_congr rfl fun e' _ ↦ ?_
          have hsplit1 : (fun j : Fin n ↦ (splitExp.symm (e', d)) j.castSucc) = e' :=
            funext fun _ ↦ by simp [splitExp]
          rw [hsplit1, Algebra.smul_def, map_mul]
          rfl
        simp_rw [hreindex]
        rw [← Equiv.sum_comp (Fin.castOrderIso hdim).toEquiv]
        change _ = (pb.basis.repr.symm (Finsupp.equivFunOnFinite.symm (eCoeff a)))
        rw [Module.Basis.repr_symm_apply, Finsupp.linearCombination_apply,
          Finsupp.sum_fintype _ _ (fun i ↦ zero_smul Q' (pb.basis i))]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk_eq : (Finsupp.equivFunOnFinite.symm (eCoeff a)) k = eCoeff a k := rfl
        rw [hk_eq, PowerBasis.coe_basis]
        rfl
      have hcomp_eq : eQ ∘ (fun a : FinExp p (n + 1) → R ↦
          ∑ e : FinExp p (n + 1), a e • Ideal.Quotient.mk I (finMonomial (p := p) e)) =
          eAdjoin ∘ eCoeff := funext hcomm
      have hbi_comp : Function.Bijective (eQ ∘ (fun a : FinExp p (n + 1) → R ↦
          ∑ e : FinExp p (n + 1), a e • Ideal.Quotient.mk I (finMonomial (p := p) e))) := by
        rw [hcomp_eq]; exact eAdjoin.bijective.comp eCoeff.bijective
      exact (eQ.bijective.of_comp_iff' _).mp hbi_comp
    -- Step 5: prove regular sequence condition for `i : Fin (n + 1)`
    refine ⟨hbi, fun i f hf ↦ ?_⟩
    refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i f hf
    · -- Case `i = Fin.last n`: reduce modulo `I_prev` via `πPoly`
      intro f hf
      have hspan_eq : Ideal.span (Set.range fun j : Fin (Fin.last n).val ↦
            q ⟨j.val, j.isLt.trans (Fin.last n).isLt⟩) = I_prev := rfl
      rw [hspan_eq] at hf ⊢
      rw [← hπPoly_ker, RingHom.mem_ker] at hf ⊢
      rw [map_mul, hπ_last] at hf
      have hmul : πPoly f * g = 0 := by
        have hunit : IsUnit (Polynomial.C (algebraMap R Q' (u_last : R))) :=
          (u_last.isUnit.map (algebraMap R Q')).map Polynomial.C
        exact hunit.mul_left_eq_zero.mp (by linear_combination hf)
      exact hg_monic.isRegular.right (by simpa only [zero_mul] using hmul)
    · -- Case `i = i₀.castSucc`: check coefficient-by-coefficient in `Polynomial`
      intro f hf
      let J : Ideal (MvPolynomial (Fin (n + 1)) R) :=
        Ideal.span (Set.range fun j : Fin i₀.castSucc.val ↦
          q ⟨j.val, j.isLt.trans i₀.castSucc.isLt⟩)
      let J' : Ideal (MvPolynomial (Fin n) R) :=
        Ideal.span (Set.range fun j : Fin i₀.val ↦
          q' ⟨j.val, j.isLt.trans i₀.isLt⟩)
      have hmem_iff : ∀ h : MvPolynomial (Fin (n + 1)) R,
          h ∈ J ↔ ∀ k : ℕ, (ePoly h).coeff k ∈ J' := by
        intro h
        constructor
        · intro hh
          refine Submodule.span_induction (p := fun x _ ↦ ∀ k, (ePoly x).coeff k ∈ J')
            ?_ (fun _ ↦ by simp) (fun a b _ _ ha hb k ↦ by
              rw [map_add, Polynomial.coeff_add]; exact J'.add_mem (ha k) (hb k))
            (fun a b _ hb k ↦ by
              rw [smul_eq_mul, map_mul, Polynomial.coeff_mul]
              exact J'.sum_mem fun xy _ ↦ J'.mul_mem_left _ (hb xy.2)) hh
          rintro _ ⟨j, rfl⟩ k
          have hqj : ePoly (q ⟨j.val, j.isLt.trans i₀.castSucc.isLt⟩) =
              Polynomial.C (q' ⟨j.val, j.isLt.trans i₀.isLt⟩) :=
            hq'_eq ⟨j.val, j.isLt.trans i₀.isLt⟩
          rw [hqj, Polynomial.coeff_C]
          split_ifs
          · exact Ideal.subset_span ⟨j, rfl⟩
          · exact J'.zero_mem
        · intro hcoeff
          have hh_eq : h = ∑ k ∈ (ePoly h).support,
              ePoly.symm (Polynomial.C ((ePoly h).coeff k)) * MvPolynomial.X (Fin.last n) ^ k := by
            apply ePoly.injective
            rw [map_sum]
            conv_lhs => rw [(ePoly h).as_sum_support_C_mul_X_pow]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [map_mul, map_pow, ePoly.apply_symm_apply, hePoly_X_last]
          rw [hh_eq]
          refine Ideal.sum_mem J fun k _ ↦ Ideal.mul_mem_right _ J ?_
          refine Submodule.span_induction (p := fun r _ ↦ ePoly.symm (Polynomial.C r) ∈ J)
            ?_ (by simp) (fun a b _ _ ha hb ↦ by rw [map_add, map_add]; exact J.add_mem ha hb)
            (fun a b _ hb ↦ by
              rw [smul_eq_mul, map_mul, map_mul]; exact J.mul_mem_left _ hb) (hcoeff k)
          rintro _ ⟨j, rfl⟩
          have hqj : ePoly (q ⟨j.val, j.isLt.trans i₀.castSucc.isLt⟩) =
              Polynomial.C (q' ⟨j.val, j.isLt.trans i₀.isLt⟩) :=
            hq'_eq ⟨j.val, j.isLt.trans i₀.isLt⟩
          rw [← hqj, ePoly.symm_apply_apply]
          exact Ideal.subset_span ⟨j, rfl⟩
      rw [hmem_iff] at hf ⊢
      intro k
      have hk := hf k
      rw [map_mul, hq'_eq i₀, Polynomial.coeff_mul_C] at hk
      exact hIH.2 i₀ ((ePoly f).coeff k) hk

/-- Elementary Koszul syzygy lemma for a regular sequence of length `n`: every relation
`∑ i, g i * q i = 0` is given by a skew-symmetric matrix `g i = ∑ j, s i j * q j`. -/
private lemma koszul_syzygy_of_regular {P : Type*} [CommRing P] :
    ∀ (n : ℕ) (q : Fin n → P),
      (∀ (i : Fin n) (f : P),
        f * q i ∈ Ideal.span (Set.range fun j : Fin i.val ↦ q ⟨j.val, j.isLt.trans i.isLt⟩) →
        f ∈ Ideal.span (Set.range fun j : Fin i.val ↦ q ⟨j.val, j.isLt.trans i.isLt⟩)) →
      ∀ g : Fin n → P, (∑ i : Fin n, g i * q i = 0) →
        ∃ s : Fin n → Fin n → P,
          (∀ i j, s j i = -s i j) ∧ (∀ i, s i i = 0) ∧
          (∀ i, g i = ∑ j : Fin n, s i j * q j)
  | 0, _, _, _, _ => ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | n + 1, q, hreg, g, hsum => by
    let q' : Fin n → P := fun j ↦ q j.castSucc
    have hlast_mem : g (Fin.last n) * q (Fin.last n) ∈
        Ideal.span (Set.range fun j : Fin (Fin.last n).val ↦
          q ⟨j.val, j.isLt.trans (Fin.last n).isLt⟩) := by
      rw [Fin.sum_univ_castSucc] at hsum
      have heq : g (Fin.last n) * q (Fin.last n) =
          ∑ j : Fin n, (-g j.castSucc) * q j.castSucc := by
        have h1 : g (Fin.last n) * q (Fin.last n) =
            -(∑ j : Fin n, g j.castSucc * q j.castSucc) := by linear_combination hsum
        rw [h1, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq]
      exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
    have hglast : g (Fin.last n) ∈ Ideal.span (Set.range q') := by
      have h := hreg (Fin.last n) (g (Fin.last n)) hlast_mem
      convert h using 2
      ext x
      simp only [q', Set.mem_range]
      exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, hy⟩⟩
    rw [Ideal.mem_span_range_iff_exists_fun] at hglast
    obtain ⟨c, hc⟩ := hglast
    -- Define modified relation `g' j = g j.castSucc + c j * q (Fin.last n)`
    let g' : Fin n → P := fun j ↦ g j.castSucc + c j * q (Fin.last n)
    have hsum' : ∑ j : Fin n, g' j * q' j = 0 := by
      rw [Fin.sum_univ_castSucc] at hsum
      have hc' : g (Fin.last n) * q (Fin.last n) =
          ∑ j : Fin n, (c j * q (Fin.last n)) * q' j := by
        rw [← hc, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [q']; ring
      have hsplit : ∑ j : Fin n, g' j * q' j =
          (∑ j : Fin n, g j.castSucc * q j.castSucc) +
            ∑ j : Fin n, (c j * q (Fin.last n)) * q' j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [g', q']; ring
      rw [hsplit, ← hc', hsum]
    have hreg' : ∀ (i : Fin n) (f : P),
        f * q' i ∈ Ideal.span (Set.range fun j : Fin i.val ↦ q' ⟨j.val, j.isLt.trans i.isLt⟩) →
        f ∈ Ideal.span (Set.range fun j : Fin i.val ↦ q' ⟨j.val, j.isLt.trans i.isLt⟩) :=
      fun i f hf ↦ hreg i.castSucc f hf
    obtain ⟨s', hskew', hdiag', hrep'⟩ := koszul_syzygy_of_regular n q' hreg' g' hsum'
    let s : Fin (n + 1) → Fin (n + 1) → P :=
      Fin.lastCases (Fin.lastCases 0 c) (fun i ↦ Fin.lastCases (-c i) (fun j ↦ s' i j))
    refine ⟨s, ?_, ?_, ?_⟩
    · intro i j
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp [s]
      · simp [s]
      · simp [s]
      · simp only [s, Fin.lastCases_castSucc]
        exact hskew' i' j'
    · intro i
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simp [s]
      · simp only [s, Fin.lastCases_castSucc]
        exact hdiag' i'
    · intro i
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · rw [Fin.sum_univ_castSucc]
        simp only [s, Fin.lastCases_last, Fin.lastCases_castSucc, zero_mul, add_zero]
        simpa [q', smul_eq_mul] using hc.symm
      · rw [Fin.sum_univ_castSucc]
        simp only [s, Fin.lastCases_last, Fin.lastCases_castSucc]
        have h := hrep' i'
        dsimp only [g', q'] at h
        linear_combination h

/-- **Nilpotent Basis Lifting Theorem**: if `ξ₀` is a nonzerodivisor in `S₀` and
`q : Fin n → MvPolynomial (Fin n) S₀` reduces mod `ξ₀` to a triangular monic-up-to-unit system,
then for every `k ≥ 1`, `MvPolynomial (Fin n) (S₀ ⧸ (ξ₀^k)) ⧸ (q)` is free over `S₀ ⧸ (ξ₀^k)`
with basis `finMonomial`. -/
lemma nilpotent_basis_bijective {S₀ : Type u} [CommRing S₀] {ξ₀ : S₀}
    (hξ₀ : IsSMulRegular S₀ ξ₀) (n : ℕ) (q : Fin n → MvPolynomial (Fin n) S₀)
    (hq : ∀ i : Fin n, ∃ (u : S₀ˣ) (c b : MvPolynomial (Fin n) S₀),
      (∀ j ∈ c.vars, j < i) ∧
      q i = MvPolynomial.C (u : S₀) * MvPolynomial.X i ^ p + c + MvPolynomial.C ξ₀ * b)
    (k : ℕ) :
    let Rk := S₀ ⧸ Ideal.span {ξ₀ ^ k}
    let mk_k : S₀ →+* Rk := Ideal.Quotient.mk (Ideal.span {ξ₀ ^ k})
    let Ik : Ideal (MvPolynomial (Fin n) Rk) :=
      Ideal.span (Set.range fun i ↦ MvPolynomial.map mk_k (q i))
    Function.Bijective (fun a : FinExp p n → Rk ↦
      ∑ e : FinExp p n, a e • Ideal.Quotient.mk Ik (finMonomial (p := p) e)) := by
  dsimp only
  let Rk := S₀ ⧸ Ideal.span {ξ₀ ^ k}
  let mk_k : S₀ →+* Rk := Ideal.Quotient.mk (Ideal.span {ξ₀ ^ k})
  let Ik : Ideal (MvPolynomial (Fin n) Rk) :=
    Ideal.span (Set.range fun i ↦ MvPolynomial.map mk_k (q i))
  let R₁ := S₀ ⧸ Ideal.span {ξ₀}
  let mk₁ : S₀ →+* R₁ := Ideal.Quotient.mk (Ideal.span {ξ₀})
  let q₁ : Fin n → MvPolynomial (Fin n) R₁ := fun i ↦ MvPolynomial.map mk₁ (q i)
  have hq₁ : ∀ i : Fin n, ∃ (u : R₁ˣ) (c : MvPolynomial (Fin n) R₁),
      (∀ j ∈ c.vars, j < i) ∧ q₁ i = MvPolynomial.C (u : R₁) * MvPolynomial.X i ^ p + c := by
    intro i
    obtain ⟨u, c, b, hc, hqi⟩ := hq i
    refine ⟨Units.map mk₁.toMonoidHom u, MvPolynomial.map mk₁ c,
      fun j hj ↦ hc j (MvPolynomial.vars_map _ _ hj), ?_⟩
    simp only [q₁, hqi, map_add, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X,
      Units.coe_map]
    have hξ0 : mk₁ ξ₀ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [hξ0, map_zero, zero_mul, add_zero]
    rfl
  have hbase := triangular_basis_and_regular (p := p) n q₁ hq₁
  dsimp only at hbase
  let I₁ : Ideal (MvPolynomial (Fin n) R₁) := Ideal.span (Set.range q₁)
  -- Helper: regular `ξ₀` in `S₀` implies regular `C ξ₀` in `MvPolynomial (Fin n) S₀`
  have hCξ₀_reg : IsSMulRegular (MvPolynomial (Fin n) S₀)
      (MvPolynomial.C ξ₀ : MvPolynomial (Fin n) S₀) := by
    intro f g hfg
    ext m
    have hm := congrArg (fun p : MvPolynomial (Fin n) S₀ ↦ p.coeff m) hfg
    simp only [smul_eq_mul, MvPolynomial.coeff_C_mul] at hm
    exact hξ₀ hm
  -- Injectivity by induction on `r`: `∑ a_e X^e = ∑ g_i q_i + C (ξ₀^r) * h` implies `ξ₀^r ∣ a_e`
  have hinj_lift : ∀ (r : ℕ) (a : FinExp p n → S₀) (g : Fin n → MvPolynomial (Fin n) S₀)
      (h : MvPolynomial (Fin n) S₀),
      (∑ e : FinExp p n, MvPolynomial.C (a e) * finMonomial (p := p) e) =
        (∑ i : Fin n, g i * q i) + MvPolynomial.C (ξ₀ ^ r) * h →
      ∀ e : FinExp p n, ξ₀ ^ r ∣ a e := by
    intro r
    induction r with
    | zero => intro a _ _ _ e; simp
    | succ r ih =>
      intro a g h heq
      -- Reduce mod `ξ₀`
      have hmod1 : (∑ e : FinExp p n, mk₁ (a e) • Ideal.Quotient.mk I₁ (finMonomial (p := p) e)) =
          0 := by
        have h1 := congrArg (fun x ↦ Ideal.Quotient.mk I₁ (MvPolynomial.map mk₁ x)) heq
        have hlhs : Ideal.Quotient.mk I₁ (MvPolynomial.map mk₁
            (∑ e : FinExp p n, MvPolynomial.C (a e) * finMonomial (p := p) e)) =
            ∑ e : FinExp p n, mk₁ (a e) • Ideal.Quotient.mk I₁ (finMonomial (p := p) e) := by
          rw [map_sum, map_sum]
          refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [map_mul, map_mul, MvPolynomial.map_C]
          have hfm : MvPolynomial.map mk₁ (finMonomial (p := p) e) = finMonomial (p := p) e := by
            simp [finMonomial, map_prod, map_pow]
          rw [hfm, Algebra.smul_def]
          rfl
        have hrhs : Ideal.Quotient.mk I₁ (MvPolynomial.map mk₁
            ((∑ i : Fin n, g i * q i) + MvPolynomial.C (ξ₀ ^ (r + 1)) * h)) = 0 := by
          have hξ0 : mk₁ ξ₀ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
          rw [map_add, map_add, map_sum, map_sum, map_mul, map_mul, MvPolynomial.map_C,
            map_pow, hξ0, zero_pow (Nat.succ_ne_zero r), map_zero, map_zero, zero_mul, add_zero]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [map_mul, map_mul]
          have hqi0 : Ideal.Quotient.mk I₁ (MvPolynomial.map mk₁ (q i)) = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
          rw [hqi0, mul_zero]
        rw [← hlhs, h1, hrhs]
      have ha0 : ∀ e, mk₁ (a e) = 0 := by
        have hzero : (fun _ : FinExp p n ↦ (0 : R₁)) = fun e ↦ mk₁ (a e) :=
          hbase.1.1 (by
            change (∑ e : FinExp p n, (0 : R₁) • Ideal.Quotient.mk I₁ (finMonomial (p := p) e)) =
              ∑ e : FinExp p n, mk₁ (a e) • Ideal.Quotient.mk I₁ (finMonomial (p := p) e)
            simp [hmod1])
        exact fun e ↦ (congrFun hzero e).symm
      have ha_dvd : ∀ e, ∃ a' : S₀, a e = ξ₀ * a' := fun e ↦
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (ha0 e))
      choose a' ha' using ha_dvd
      -- Now mod `ξ₀`, `∑ (map mk₁ (g i)) * q₁ i = 0`
      have hsyz : ∑ i : Fin n, MvPolynomial.map mk₁ (g i) * q₁ i = 0 := by
        have h1 := congrArg (MvPolynomial.map mk₁) heq
        have hξ0 : mk₁ ξ₀ = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
        rw [map_sum, map_add, map_sum, map_mul, MvPolynomial.map_C, map_pow, hξ0,
          zero_pow (Nat.succ_ne_zero r), map_zero, zero_mul, add_zero] at h1
        have hlhs0 : ∑ e : FinExp p n, MvPolynomial.map mk₁
            (MvPolynomial.C (a e) * finMonomial (p := p) e) = 0 :=
          Finset.sum_eq_zero fun e _ ↦ by
            rw [map_mul, MvPolynomial.map_C, ha0 e, map_zero, zero_mul]
        rw [hlhs0] at h1
        simpa only [map_mul, q₁] using h1.symm
      obtain ⟨s₁, hskew₁, hdiag₁, hrep₁⟩ :=
        koszul_syzygy_of_regular n q₁ hbase.2 (fun i ↦ MvPolynomial.map mk₁ (g i)) hsyz
      -- Lift `s₁` to a skew-symmetric matrix `S` over `MvPolynomial (Fin n) S₀`
      have hsurj_map : Function.Surjective (MvPolynomial.map mk₁ :
          MvPolynomial (Fin n) S₀ →+* MvPolynomial (Fin n) R₁) :=
        MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
      let S_raw : Fin n → Fin n → MvPolynomial (Fin n) S₀ :=
        fun i j ↦ Classical.choose (hsurj_map (s₁ i j))
      have hS_raw (i j : Fin n) : MvPolynomial.map mk₁ (S_raw i j) = s₁ i j :=
        Classical.choose_spec (hsurj_map (s₁ i j))
      let S : Fin n → Fin n → MvPolynomial (Fin n) S₀ :=
        fun i j ↦ if i < j then S_raw i j else if j < i then -S_raw j i else 0
      have hS_skew : ∀ i j, S j i = -S i j := by
        intro i j
        dsimp only [S]
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [hij, not_lt.mpr hij.le]
        · simp
        · simp [hji, not_lt.mpr hji.le]
      have hS_map : ∀ i j, MvPolynomial.map mk₁ (S i j) = s₁ i j := by
        intro i j
        dsimp only [S]
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [hij, hS_raw]
        · simp [hdiag₁]
        · simp only [not_lt.mpr hji.le, hji, ↓reduceIte, map_neg, hS_raw]
          rw [hskew₁, neg_neg]
      -- Each `g i - ∑ j, S i j * q j` is divisible by `C ξ₀`
      have hg_div : ∀ i : Fin n, ∃ g' : MvPolynomial (Fin n) S₀,
          g i - ∑ j : Fin n, S i j * q j = MvPolynomial.C ξ₀ * g' := by
        intro i
        have h0 : MvPolynomial.map mk₁ (g i - ∑ j : Fin n, S i j * q j) = 0 := by
          rw [map_sub, map_sum]
          simp_rw [map_mul, hS_map]
          rw [← hrep₁ i, sub_self]
        let f := g i - ∑ j : Fin n, S i j * q j
        have hcoeff_div : ∀ m : Fin n →₀ ℕ, ∃ c : S₀, f.coeff m = ξ₀ * c := fun m ↦ by
          have hm : mk₁ (f.coeff m) = 0 := by
            have hcm := congrArg (fun p : MvPolynomial (Fin n) R₁ ↦ p.coeff m) h0
            rw [MvPolynomial.coeff_map] at hcm
            simpa only [AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply] using hcm
          exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm)
        refine ⟨∑ m ∈ f.support, MvPolynomial.monomial m (Classical.choose (hcoeff_div m)), ?_⟩
        ext m
        rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
        simp_rw [MvPolynomial.coeff_monomial]
        rw [Finset.sum_ite_eq]
        split_ifs with hm
        · exact Classical.choose_spec (hcoeff_div m)
        · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero]
      choose g' hg' using hg_div
      -- Skew-symmetry kills `∑ i, ∑ j, S i j * q j * q i`
      have hskew_sum : ∑ i : Fin n, (∑ j : Fin n, S i j * q j) * q i = 0 := by
        have hdouble : (∑ i : Fin n, (∑ j : Fin n, S i j * q j) * q i) =
            ∑ x : Fin n × Fin n, S x.1 x.2 * q x.2 * q x.1 := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
        rw [hdouble]
        -- Pair `(i, j)` with `(j, i)` (and diagonal `i = j` has `S i i = 0`)
        let lower : Finset (Fin n × Fin n) := Finset.univ.filter fun x ↦ x.1 < x.2
        have hsplit : ∑ x : Fin n × Fin n, S x.1 x.2 * q x.2 * q x.1 =
            ∑ x ∈ lower, (S x.1 x.2 * q x.2 * q x.1 + S x.2 x.1 * q x.1 * q x.2) := by
          let upper : Finset (Fin n × Fin n) := Finset.univ.filter fun x ↦ x.2 < x.1
          let diag : Finset (Fin n × Fin n) := Finset.univ.filter fun x ↦ x.1 = x.2
          have hunion : (Finset.univ : Finset (Fin n × Fin n)) = lower ∪ upper ∪ diag := by
            ext ⟨i, j⟩
            simp only [lower, upper, diag, Finset.mem_univ, Finset.mem_union, Finset.mem_filter,
              true_and, true_iff]
            rcases lt_trichotomy i j with h | h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr h
            · exact Or.inl (Or.inr h)
          have hd1 : Disjoint lower upper := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
            lt_asymm h1 h2
          have hd2 : Disjoint (lower ∪ upper) diag := by
            rw [Finset.disjoint_union_left]
            exact ⟨Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ ne_of_lt h1 h2,
              Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ ne_of_gt h1 h2⟩
          rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1]
          have hdiag0 : ∑ x ∈ diag, S x.1 x.2 * q x.2 * q x.1 = 0 :=
            Finset.sum_eq_zero fun x hx ↦ by
              have hxx : x.1 = x.2 := (Finset.mem_filter.mp hx).2
              rw [hxx]
              have h0 : S x.2 x.2 = 0 := by simp [S]
              rw [h0, zero_mul, zero_mul]
          have hupper : ∑ x ∈ upper, S x.1 x.2 * q x.2 * q x.1 =
              ∑ x ∈ lower, S x.2 x.1 * q x.1 * q x.2 :=
            Finset.sum_nbij Prod.swap
              (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
              (fun _ _ _ _ h ↦ Prod.swap_injective h)
              (fun y hy ↦ ⟨Prod.swap y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp hy).2⟩, Prod.swap_swap y⟩)
              (fun _ _ ↦ rfl)
          rw [hdiag0, add_zero, hupper, Finset.sum_add_distrib]
        rw [hsplit]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        rw [hS_skew x.1 x.2]
        ring
      -- Cancel `C ξ₀` from `heq`
      have hcancel : (∑ e : FinExp p n, MvPolynomial.C (a' e) * finMonomial (p := p) e) =
          (∑ i : Fin n, g' i * q i) + MvPolynomial.C (ξ₀ ^ r) * h := by
        refine hCξ₀_reg ?_
        simp only [smul_eq_mul, mul_add, Finset.mul_sum]
        have hL : (∑ e : FinExp p n, MvPolynomial.C ξ₀ *
            (MvPolynomial.C (a' e) * finMonomial (p := p) e)) =
            ∑ e : FinExp p n, MvPolynomial.C (a e) * finMonomial (p := p) e :=
          Finset.sum_congr rfl fun e _ ↦ by rw [ha' e, map_mul, mul_assoc]
        have hR : (∑ i : Fin n, MvPolynomial.C ξ₀ * (g' i * q i)) =
            ∑ i : Fin n, g i * q i := by
          have hg_eq : ∀ i, g i = (∑ j : Fin n, S i j * q j) + MvPolynomial.C ξ₀ * g' i :=
            fun i ↦ by linear_combination hg' i
          calc ∑ i : Fin n, MvPolynomial.C ξ₀ * (g' i * q i)
              = (∑ i : Fin n, (∑ j : Fin n, S i j * q j) * q i) +
                  ∑ i : Fin n, (MvPolynomial.C ξ₀ * g' i) * q i := by
                rw [hskew_sum, zero_add]; exact Finset.sum_congr rfl fun i _ ↦ by ring
            _ = ∑ i : Fin n, g i * q i := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ ↦ by rw [hg_eq i]; ring
        rw [hL, hR, ← mul_assoc, ← map_mul, ← pow_succ', heq]
      intro e
      obtain ⟨d, hd⟩ := ih a' g' h hcancel e
      refine ⟨d, ?_⟩
      rw [ha' e, hd, pow_succ', mul_assoc]
  -- Now prove both injectivity and surjectivity of `Φ_k`
  constructor
  · -- Injectivity
    intro a₁ a₂ ha
    dsimp only at ha
    have hdiff : ∑ e : FinExp p n,
        (a₁ e - a₂ e) • Ideal.Quotient.mk Ik (finMonomial (p := p) e) = 0 := by
      simp_rw [sub_smul]
      rw [Finset.sum_sub_distrib, ha, sub_self]
    let a : FinExp p n → S₀ := fun e ↦ Classical.choose (Ideal.Quotient.mk_surjective (a₁ e - a₂ e))
    have ha_mk : ∀ e, mk_k (a e) = a₁ e - a₂ e :=
      fun e ↦ Classical.choose_spec (Ideal.Quotient.mk_surjective (a₁ e - a₂ e))
    have hmem : (∑ e : FinExp p n, MvPolynomial.C (a₁ e - a₂ e) * finMonomial (p := p) e) ∈ Ik := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
      have hsum : (∑ e : FinExp p n, Ideal.Quotient.mk Ik
          (MvPolynomial.C (a₁ e - a₂ e) * finMonomial (p := p) e)) =
          ∑ e : FinExp p n, (a₁ e - a₂ e) • Ideal.Quotient.mk Ik (finMonomial (p := p) e) :=
        Finset.sum_congr rfl fun e _ ↦ by rw [map_mul, Algebra.smul_def]; rfl
      rw [hsum]
      exact hdiff
    rw [Ideal.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨gk, hgk⟩ := hmem
    have hsurj_k : Function.Surjective (MvPolynomial.map mk_k :
        MvPolynomial (Fin n) S₀ →+* MvPolynomial (Fin n) Rk) :=
      MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
    let g : Fin n → MvPolynomial (Fin n) S₀ := fun i ↦ Classical.choose (hsurj_k (gk i))
    have hg_mk : ∀ i, MvPolynomial.map mk_k (g i) = gk i :=
      fun i ↦ Classical.choose_spec (hsurj_k (gk i))
    let diff : MvPolynomial (Fin n) S₀ :=
      (∑ e : FinExp p n, MvPolynomial.C (a e) * finMonomial (p := p) e) - ∑ i : Fin n, g i * q i
    have hdiff0 : MvPolynomial.map mk_k diff = 0 := by
      rw [map_sub, map_sum, map_sum]
      have hL : (∑ e : FinExp p n, MvPolynomial.map mk_k
          (MvPolynomial.C (a e) * finMonomial (p := p) e)) =
          ∑ e : FinExp p n, MvPolynomial.C (a₁ e - a₂ e) * finMonomial (p := p) e :=
        Finset.sum_congr rfl fun e _ ↦ by
          rw [map_mul, MvPolynomial.map_C, ha_mk e]
          congr 1; simp [finMonomial, map_prod, map_pow]
      have hR : (∑ i : Fin n, MvPolynomial.map mk_k (g i * q i)) =
          ∑ i : Fin n, gk i * MvPolynomial.map mk_k (q i) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, hg_mk i]
      rw [hL, hR, hgk, sub_self]
    have hdiff_div : ∀ m : Fin n →₀ ℕ, ∃ c : S₀, diff.coeff m = ξ₀ ^ k * c := fun m ↦ by
      have hm : mk_k (diff.coeff m) = 0 := by
        have hcm := congrArg (fun p : MvPolynomial (Fin n) Rk ↦ p.coeff m) hdiff0
        rw [MvPolynomial.coeff_map] at hcm
        simpa only [AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply] using hcm
      exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm)
    let h : MvPolynomial (Fin n) S₀ :=
      ∑ m ∈ diff.support, MvPolynomial.monomial m (Classical.choose (hdiff_div m))
    have hdiff_eq : diff = MvPolynomial.C (ξ₀ ^ k) * h := by
      ext m
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
      simp_rw [MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq]
      split_ifs with hm
      · exact Classical.choose_spec (hdiff_div m)
      · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero]
    have hlift_eq : (∑ e : FinExp p n, MvPolynomial.C (a e) * finMonomial (p := p) e) =
        (∑ i : Fin n, g i * q i) + MvPolynomial.C (ξ₀ ^ k) * h := by
      linear_combination hdiff_eq
    have hdvd := hinj_lift k a g h hlift_eq
    funext e
    have h0 : mk_k (a e) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (hdvd e))
    rw [ha_mk e] at h0
    exact sub_eq_zero.mp h0
  · -- Surjectivity by nilpotent Nakayama on `j = 0, ..., k`
    have hstep : ∀ j : ℕ, ∀ y : MvPolynomial (Fin n) Rk ⧸ Ik,
        ∃ (a : FinExp p n → Rk) (z : MvPolynomial (Fin n) Rk ⧸ Ik),
          y = (∑ e : FinExp p n, a e • Ideal.Quotient.mk Ik (finMonomial (p := p) e)) +
            (mk_k ξ₀) ^ j • z := by
      intro j
      induction j with
      | zero =>
        intro y
        exact ⟨0, y, by simp⟩
      | succ j ih =>
        intro y
        obtain ⟨a, z, hy⟩ := ih y
        -- Lift `z` mod `ξ₀` using surjectivity of base map `hbase.1.2`
        obtain ⟨zf, rfl⟩ := Ideal.Quotient.mk_surjective z
        obtain ⟨z₀, hz₀⟩ := MvPolynomial.map_surjective mk_k Ideal.Quotient.mk_surjective zf
        obtain ⟨a₁, ha₁⟩ := hbase.1.2 (Ideal.Quotient.mk I₁ (MvPolynomial.map mk₁ z₀))
        change (∑ e : FinExp p n, a₁ e • Ideal.Quotient.mk I₁ (finMonomial (p := p) e)) = _ at ha₁
        let lift_a : FinExp p n → S₀ :=
          fun e ↦ Classical.choose (Ideal.Quotient.mk_surjective (a₁ e))
        have hlift_a : ∀ e, mk₁ (lift_a e) = a₁ e :=
          fun e ↦ Classical.choose_spec (Ideal.Quotient.mk_surjective (a₁ e))
        -- `z₀ - ∑ C (lift_a e) * finMonomial e` maps to `0` in `MvPolynomial (Fin n) R₁ ⧸ I₁`
        have hmod1_z : MvPolynomial.map mk₁
            (z₀ - ∑ e : FinExp p n, MvPolynomial.C (lift_a e) * finMonomial (p := p) e) ∈ I₁ := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, map_sum, map_sum]
          have hsum : (∑ e : FinExp p n, Ideal.Quotient.mk I₁
              (MvPolynomial.map mk₁ (MvPolynomial.C (lift_a e) * finMonomial (p := p) e))) =
              ∑ e : FinExp p n, a₁ e • Ideal.Quotient.mk I₁ (finMonomial (p := p) e) :=
            Finset.sum_congr rfl fun e _ ↦ by
              rw [map_mul, MvPolynomial.map_C, hlift_a e, map_mul]
              have hfm : MvPolynomial.map mk₁ (finMonomial (p := p) e) =
                  finMonomial (p := p) e := by
                simp [finMonomial, map_prod, map_pow]
              rw [hfm, Algebra.smul_def]; rfl
          rw [hsum, ha₁, sub_self]
        rw [Ideal.mem_span_range_iff_exists_fun] at hmod1_z
        obtain ⟨g₁, hg₁⟩ := hmod1_z
        have hsurj₁ : Function.Surjective (MvPolynomial.map mk₁ :
            MvPolynomial (Fin n) S₀ →+* MvPolynomial (Fin n) R₁) :=
          MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
        let g₀ : Fin n → MvPolynomial (Fin n) S₀ := fun i ↦ Classical.choose (hsurj₁ (g₁ i))
        have hg₀ : ∀ i, MvPolynomial.map mk₁ (g₀ i) = g₁ i :=
          fun i ↦ Classical.choose_spec (hsurj₁ (g₁ i))
        let rem : MvPolynomial (Fin n) S₀ :=
          z₀ - (∑ e : FinExp p n, MvPolynomial.C (lift_a e) * finMonomial (p := p) e) -
            ∑ i : Fin n, g₀ i * q i
        have hrem0 : MvPolynomial.map mk₁ rem = 0 := by
          rw [map_sub, map_sum]
          have hR : (∑ i : Fin n, MvPolynomial.map mk₁ (g₀ i * q i)) =
              ∑ i : Fin n, g₁ i * q₁ i :=
            Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, hg₀ i]
          rw [hR, hg₁, sub_self]
        have hrem_div : ∀ m : Fin n →₀ ℕ, ∃ c : S₀, rem.coeff m = ξ₀ * c := fun m ↦ by
          have hm : mk₁ (rem.coeff m) = 0 := by
            have hcm := congrArg (fun p : MvPolynomial (Fin n) R₁ ↦ p.coeff m) hrem0
            rw [MvPolynomial.coeff_map] at hcm
            simpa only [AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply] using hcm
          exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm)
        let w₀ : MvPolynomial (Fin n) S₀ :=
          ∑ m ∈ rem.support, MvPolynomial.monomial m (Classical.choose (hrem_div m))
        have hrem_eq : rem = MvPolynomial.C ξ₀ * w₀ := by
          ext m
          rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_sum]
          simp_rw [MvPolynomial.coeff_monomial]
          rw [Finset.sum_ite_eq]
          split_ifs with hm
          · exact Classical.choose_spec (hrem_div m)
          · rw [MvPolynomial.notMem_support_iff.mp hm, mul_zero]
        have hz_eq : Ideal.Quotient.mk Ik zf =
            (∑ e : FinExp p n, mk_k (lift_a e) • Ideal.Quotient.mk Ik (finMonomial (p := p) e)) +
            mk_k ξ₀ • Ideal.Quotient.mk Ik (MvPolynomial.map mk_k w₀) := by
          rw [← hz₀]
          have hz₀_eq : z₀ =
              (∑ e : FinExp p n, MvPolynomial.C (lift_a e) * finMonomial (p := p) e) +
              (∑ i : Fin n, g₀ i * q i) + MvPolynomial.C ξ₀ * w₀ := by
            linear_combination hrem_eq
          rw [hz₀_eq, map_add, map_add, map_add, map_add, map_sum, map_sum, map_sum, map_sum,
            map_mul, map_mul, MvPolynomial.map_C]
          have hI0 : ∑ i : Fin n, Ideal.Quotient.mk Ik (MvPolynomial.map mk_k (g₀ i * q i)) = 0 :=
            Finset.sum_eq_zero fun i _ ↦ by
              rw [map_mul, map_mul]
              have hqi0 : Ideal.Quotient.mk Ik (MvPolynomial.map mk_k (q i)) = 0 :=
                Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
              rw [hqi0, mul_zero]
          have hsum_eq : (∑ e : FinExp p n, Ideal.Quotient.mk Ik
              (MvPolynomial.map mk_k (MvPolynomial.C (lift_a e) * finMonomial (p := p) e))) =
              ∑ e : FinExp p n, mk_k (lift_a e) • Ideal.Quotient.mk Ik (finMonomial (p := p) e) :=
            Finset.sum_congr rfl fun e _ ↦ by
              rw [map_mul, MvPolynomial.map_C, map_mul]
              have hfm : MvPolynomial.map mk_k (finMonomial (p := p) e) =
                  finMonomial (p := p) e := by
                simp [finMonomial, map_prod, map_pow]
              rw [hfm, Algebra.smul_def]; rfl
          rw [hI0, add_zero, hsum_eq, Algebra.smul_def]
          rfl
        refine ⟨fun e ↦ a e + (mk_k ξ₀) ^ j * mk_k (lift_a e),
          Ideal.Quotient.mk Ik (MvPolynomial.map mk_k w₀), ?_⟩
        rw [hy, hz_eq, smul_add, Finset.smul_sum, ← add_assoc, ← Finset.sum_add_distrib]
        congr 1
        · refine Finset.sum_congr rfl fun e _ ↦ ?_
          rw [add_smul, mul_smul]
        · rw [smul_smul, ← pow_succ]
    intro y
    obtain ⟨a, z, hy⟩ := hstep k y
    refine ⟨a, ?_⟩
    have h0 : (mk_k ξ₀) ^ k = 0 := by
      rw [← map_pow]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    rw [hy, h0, zero_smul, add_zero]

/-- Infinite exponent basis `B_inf := {e : ℕ →₀ ℕ // ∀ i, e i < p}`. -/
abbrev InfExp (p : ℕ) := { e : ℕ →₀ ℕ // ∀ i : ℕ, e i < p }

/-- The monomial `∏ i ∈ e.1.support, X i ^ (e.1 i)` in `MvPolynomial ℕ R`. -/
noncomputable def infMonomial {R : Type*} [CommRing R] (e : InfExp p) : MvPolynomial ℕ R :=
  MvPolynomial.monomial e.val 1

/-- The `k`-th stage ring `B_k := MvPolynomial ℕ (S₀ ⧸ (ξ₀ ^ k)) ⧸ (Em_n)`. -/
noncomputable abbrev PrismStage {S₀ : Type u} [CommRing S₀] (ξ gLift : WittVector p S₀) (k : ℕ) :
    Type u :=
  MvPolynomial ℕ (S₀ ⧸ Ideal.span {(ξ.coeff 0) ^ k}) ⧸
    Ideal.span (Set.range fun n : ℕ ↦
      MvPolynomial.map (Ideal.Quotient.mk (Ideal.span {(ξ.coeff 0) ^ k}))
        (prismEqModP (p := p) ξ gLift n))

/-- The canonical `(S₀ ⧸ (ξ₀^k))`-linear basis map
`(InfExp p →₀ R_k) →ₗ[R_k] PrismStage ξ gLift k`. -/
noncomputable def prismStageBasisMap {S₀ : Type u} [CommRing S₀]
    (ξ gLift : WittVector p S₀) (k : ℕ) :
    (InfExp p →₀ (S₀ ⧸ Ideal.span {(ξ.coeff 0) ^ k})) →ₗ[S₀ ⧸ Ideal.span {(ξ.coeff 0) ^ k}]
      PrismStage (p := p) ξ gLift k :=
  Finsupp.linearCombination (S₀ ⧸ Ideal.span {(ξ.coeff 0) ^ k}) fun e : InfExp p ↦
    Ideal.Quotient.mk _ (infMonomial (p := p) e)

@[simp]
lemma prismStageBasisMap_single {S₀ : Type u} [CommRing S₀]
    (ξ gLift : WittVector p S₀) (k : ℕ) (e : InfExp p)
    (r : S₀ ⧸ Ideal.span {(ξ.coeff 0) ^ k}) :
    prismStageBasisMap (p := p) ξ gLift k (Finsupp.single e r) =
      r • Ideal.Quotient.mk _ (infMonomial (p := p) e) :=
  Finsupp.linearCombination_single _ _ _

/-- **Freeness of every prismatic stage `B_k`**: for every `k : ℕ`, `prismStageBasisMap ξ gLift k`
is a linear isomorphism `(InfExp p →₀ S₀ ⧸ (ξ₀^k)) ≃ₗ PrismStage ξ gLift k`. -/
lemma prismStageBasisMap_bijective {S₀ : Type u} [CommRing S₀] [CharP S₀ p]
    {ξ : WittVector p S₀} (hξ : ξ.IsDistinguished) (hξ₀ : IsSMulRegular S₀ (ξ.coeff 0))
    (gLift : WittVector p S₀) (k : ℕ) :
    Function.Bijective (prismStageBasisMap (p := p) ξ gLift k) := by
  let ξ₀ : S₀ := ξ.coeff 0
  let Rk := S₀ ⧸ Ideal.span {ξ₀ ^ k}
  let mk_k : S₀ →+* Rk := Ideal.Quotient.mk (Ideal.span {ξ₀ ^ k})
  let Ik : Ideal (MvPolynomial ℕ Rk) :=
    Ideal.span (Set.range fun n : ℕ ↦ MvPolynomial.map mk_k (prismEqModP (p := p) ξ gLift n))
  have hu1 : IsUnit (ξ.coeff 1) := WittVector.isDistinguished_iff.mp hξ
  obtain ⟨u1, hu1_eq⟩ := hu1
  -- Extract decomposition data for every `n`
  have hdec := fun n ↦ prismEqModP_decomp (p := p) ξ gLift n
  choose Cm Bm hCm hBm hE_eq using hdec
  -- For `m ≥ k`, define truncated polynomials `q_m : Fin (m + 1) → MvPolynomial (Fin (m + 1)) S₀`
  let trunc (m : ℕ) : MvPolynomial ℕ S₀ →+* MvPolynomial (Fin (m + 1)) S₀ :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun j ↦
      if h : j < m + 1 then MvPolynomial.X ⟨j, h⟩ else 0
  let emb (m : ℕ) : MvPolynomial (Fin (m + 1)) S₀ →+* MvPolynomial ℕ S₀ :=
    (MvPolynomial.rename (Fin.val : Fin (m + 1) → ℕ)).toRingHom
  let truncK (m : ℕ) : MvPolynomial ℕ Rk →+* MvPolynomial (Fin (m + 1)) Rk :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun j ↦
      if h : j < m + 1 then MvPolynomial.X ⟨j, h⟩ else 0
  let embK (m : ℕ) : MvPolynomial (Fin (m + 1)) Rk →+* MvPolynomial ℕ Rk :=
    (MvPolynomial.rename (Fin.val : Fin (m + 1) → ℕ)).toRingHom
  have hemb_trunc_id : ∀ {R : Type u} [CommRing R] (m : ℕ) (f : MvPolynomial ℕ R),
      f.vars ⊆ Finset.range (m + 1) →
      MvPolynomial.rename (Fin.val : Fin (m + 1) → ℕ)
        (MvPolynomial.eval₂Hom MvPolynomial.C
          (fun j ↦ if h : j < m + 1 then
            (MvPolynomial.X ⟨j, h⟩ : MvPolynomial (Fin (m + 1)) R) else 0)
          f) = f := by
    intro R _ m f hf
    rw [f.as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.eval₂Hom_C,
      MvPolynomial.rename_C]
    congr 1
    rw [Finsupp.prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    have hjm : j < m + 1 := Finset.mem_range.mp
      (hf ((MvPolynomial.mem_vars_iff_mem_support _).mpr ⟨d, hd, hj⟩))
    rw [map_pow, map_pow, MvPolynomial.eval₂Hom_X']
    simp only [hjm, ↓reduceDIte, MvPolynomial.rename_X]
  have htrunc_emb_id : ∀ {R : Type u} [CommRing R] (m : ℕ) (f : MvPolynomial (Fin (m + 1)) R),
      MvPolynomial.eval₂Hom MvPolynomial.C
        (fun j ↦ if h : j < m + 1 then
          (MvPolynomial.X ⟨j, h⟩ : MvPolynomial (Fin (m + 1)) R) else 0)
        (MvPolynomial.rename (Fin.val : Fin (m + 1) → ℕ) f) = f := by
    intro R _ m f
    let comp : MvPolynomial (Fin (m + 1)) R →+* MvPolynomial (Fin (m + 1)) R :=
      (MvPolynomial.eval₂Hom MvPolynomial.C
        (fun j ↦ if h : j < m + 1 then MvPolynomial.X ⟨j, h⟩ else 0)).comp
        (MvPolynomial.rename (Fin.val : Fin (m + 1) → ℕ)).toRingHom
    have hcomp : comp = RingHom.id _ := by
      apply MvPolynomial.ringHom_ext
      · intro r
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.rename _ (MvPolynomial.C r)) =
          MvPolynomial.C r
        rw [MvPolynomial.rename_C, MvPolynomial.eval₂Hom_C]
      · intro i
        change MvPolynomial.eval₂Hom _ _ (MvPolynomial.rename _ (MvPolynomial.X i)) =
          MvPolynomial.X i
        rw [MvPolynomial.rename_X, MvPolynomial.eval₂Hom_X']
        simp only [i.isLt, ↓reduceDIte]
    exact RingHom.congr_fun hcomp f
  have htrunc_map : ∀ (m : ℕ) (f : MvPolynomial ℕ S₀),
      truncK m (MvPolynomial.map mk_k f) = MvPolynomial.map mk_k (trunc m f) := by
    intro m f
    let lhs := (truncK m).comp (MvPolynomial.map mk_k)
    let rhs := (MvPolynomial.map mk_k).comp (trunc m)
    have heq : lhs = rhs := by
      apply MvPolynomial.ringHom_ext
      · intro s
        change truncK m (MvPolynomial.map mk_k (MvPolynomial.C s)) =
          MvPolynomial.map mk_k (trunc m (MvPolynomial.C s))
        simp [truncK, trunc]
      · intro j
        change truncK m (MvPolynomial.map mk_k (MvPolynomial.X j)) =
          MvPolynomial.map mk_k (trunc m (MvPolynomial.X j))
        dsimp only [truncK, trunc]
        rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_X']
        split_ifs <;> simp
    exact RingHom.congr_fun heq f
  have hemb_map : ∀ (m : ℕ) (f : MvPolynomial (Fin (m + 1)) S₀),
      embK m (MvPolynomial.map mk_k f) = MvPolynomial.map mk_k (emb m f) := by
    intro m f
    let lhs := (embK m).comp (MvPolynomial.map mk_k)
    let rhs := (MvPolynomial.map mk_k).comp (emb m)
    have heq : lhs = rhs := by
      apply MvPolynomial.ringHom_ext
      · intro s
        change embK m (MvPolynomial.map mk_k (MvPolynomial.C s)) =
          MvPolynomial.map mk_k (emb m (MvPolynomial.C s))
        simp [embK, emb]
      · intro i
        change embK m (MvPolynomial.map mk_k (MvPolynomial.X i)) =
          MvPolynomial.map mk_k (emb m (MvPolynomial.X i))
        simp [embK, emb]
    exact RingHom.congr_fun heq f
  -- For `m ≥ k`, `q_m i := trunc m (prismEqModP ξ gLift i)` satisfies `nilpotent_basis_bijective`
  -- AND `embK m (map mk_k (q_m i)) = map mk_k (prismEqModP ξ gLift i)`!
  have hqm_props : ∀ (m : ℕ), k ≤ m →
      let qm : Fin (m + 1) → MvPolynomial (Fin (m + 1)) S₀ :=
        fun i ↦ trunc m (prismEqModP (p := p) ξ gLift i.val)
      (∀ i : Fin (m + 1), ∃ (u : S₀ˣ) (c b : MvPolynomial (Fin (m + 1)) S₀),
        (∀ j ∈ c.vars, j < i) ∧
        qm i = MvPolynomial.C (u : S₀) * MvPolynomial.X i ^ p + c + MvPolynomial.C ξ₀ * b) ∧
      (∀ i : Fin (m + 1), embK m (MvPolynomial.map mk_k (qm i)) =
        MvPolynomial.map mk_k (prismEqModP (p := p) ξ gLift i.val)) := by
    intro m hkm
    dsimp only
    constructor
    · intro i
      refine ⟨u1 ^ (p ^ i.val), trunc m (Cm i.val),
        trunc m (MvPolynomial.C (ξ₀ ^ (p ^ (i.val + 1) - 1)) * MvPolynomial.X (i.val + 1) +
          Bm i.val), ?_, ?_⟩
      · intro j hj
        have hsub : (trunc m (Cm i.val)).vars ⊆ (Cm i.val).vars.biUnion
            (fun l ↦ (if h : l < m + 1 then
              (MvPolynomial.X ⟨l, h⟩ : MvPolynomial (Fin (m + 1)) S₀) else 0).vars) := by
          nth_rw 1 [(Cm i.val).as_sum]
          rw [map_sum]
          refine (MvPolynomial.vars_sum_subset _ _).trans ?_
          rw [Finset.biUnion_subset]
          intro d hd
          dsimp only [trunc]
          rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C]
          refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset (by simp) ?_)
          rw [Finsupp.prod, map_prod]
          intro x hx
          obtain ⟨l, hl, hxl⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_prod _ hx)
          rw [map_pow, MvPolynomial.eval₂Hom_X'] at hxl
          exact Finset.mem_biUnion.mpr
            ⟨l, (MvPolynomial.mem_vars_iff_mem_support _).mpr ⟨d, hd, hl⟩,
              MvPolynomial.vars_pow _ _ hxl⟩
        obtain ⟨l, hlC, hjl⟩ := Finset.mem_biUnion.mp (hsub hj)
        have hli : l < i.val := Finset.mem_range.mp (hCm i.val hlC)
        have hlm : l < m + 1 := hli.trans i.isLt
        simp only [hlm, ↓reduceDIte] at hjl
        have hjeq := vars_X_mem_eq hjl
        subst hjeq
        exact hli
      · have hpos : 1 ≤ p ^ (i.val + 1) := Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
        have hpow : ξ₀ ^ (p ^ (i.val + 1)) = ξ₀ * ξ₀ ^ (p ^ (i.val + 1) - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hpos]
        rw [hE_eq i.val, hpow]
        dsimp only [trunc]
        simp only [map_add, map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X',
          i.isLt, ↓reduceDIte, Units.val_pow_eq_pow_val, hu1_eq]
        ring
    · intro i
      rw [hemb_map, hE_eq i.val]
      have hC_id : emb m (trunc m (Cm i.val)) = Cm i.val :=
        hemb_trunc_id m (Cm i.val) ((hCm i.val).trans (Finset.range_mono (by omega)))
      have hB_id : emb m (trunc m (Bm i.val)) = Bm i.val :=
        hemb_trunc_id m (Bm i.val) ((hBm i.val).trans (Finset.range_mono (by omega)))
      simp only [map_add, map_mul, map_pow]
      rw [hC_id, hB_id]
      dsimp only [emb, trunc]
      simp only [MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.eval₂Hom_C,
        MvPolynomial.eval₂Hom_X', AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.rename_C, MvPolynomial.rename_X, i.isLt, ↓reduceDIte]
      by_cases hi : i.val + 1 < m + 1
      · simp only [hi, ↓reduceDIte, MvPolynomial.rename_X, MvPolynomial.map_X]
      · have him : i.val = m := by omega
        have hk_le : k ≤ p ^ (i.val + 1) := Nat.le_of_lt <| by
          have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
          calc k ≤ m := hkm
            _ < m + 1 := Nat.lt_succ_self m
            _ < 2 ^ (m + 1) := Nat.lt_two_pow_self
            _ ≤ p ^ (m + 1) := Nat.pow_le_pow_left hp2 (m + 1)
            _ = p ^ (i.val + 1) := by rw [him]
        have hξ_zero : mk_k (ξ.coeff 0 ^ (p ^ (i.val + 1))) = 0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          exact pow_dvd_pow ξ₀ hk_le
        have hCξ_zero : (MvPolynomial.C (mk_k (ξ.coeff 0)) ^ (p ^ (i.val + 1)) :
            MvPolynomial ℕ Rk) = 0 := by
          rw [← map_pow, ← map_pow, hξ_zero, map_zero]
        simp only [hi, ↓reduceDIte, map_zero, mul_zero, hCξ_zero, zero_mul]
  -- Helper: embed `FinExp p (m + 1)` into `InfExp p`
  let liftExp (m : ℕ) (e : FinExp p (m + 1)) : InfExp p :=
    ⟨(Finsupp.equivFunOnFinite.symm (fun i ↦ (e i : ℕ))).embDomain
      ⟨Fin.val, Fin.val_injective⟩, fun j ↦ by
      by_cases hj : j < m + 1
      · have h1 : (Finsupp.embDomain ⟨Fin.val, Fin.val_injective⟩
            (Finsupp.equivFunOnFinite.symm (fun i ↦ (e i : ℕ)))) j = (e ⟨j, hj⟩ : ℕ) :=
          Finsupp.embDomain_apply_self ⟨Fin.val, Fin.val_injective⟩ _ ⟨j, hj⟩
        rw [h1]
        exact (e ⟨j, hj⟩).isLt
      · have hnot : j ∉ Set.range (Fin.val : Fin (m + 1) → ℕ) := by
          rintro ⟨a, rfl⟩; exact hj a.isLt
        rw [Finsupp.embDomain_of_notMem_range _ _ _ hnot]
        exact (Fact.out : p.Prime).pos⟩
  have hemb_finMonomial : ∀ (m : ℕ) (e : FinExp p (m + 1)),
      embK m (finMonomial (p := p) e) = infMonomial (p := p) (liftExp m e) := by
    intro m e
    dsimp only [embK]
    rw [finMonomial, infMonomial, MvPolynomial.monomial_eq, map_one, one_mul, map_prod]
    simp_rw [map_pow, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X]
    rw [Finsupp.prod_embDomain]
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
    rfl
  constructor
  · -- Injectivity of `prismStageBasisMap`
    intro c₁ c₂ hc
    have hdiff : prismStageBasisMap (p := p) ξ gLift k (c₁ - c₂) = 0 := by
      rw [map_sub, hc, sub_self]
    let c := c₁ - c₂
    have hmem : (∑ e ∈ c.support, MvPolynomial.C (c e) * infMonomial (p := p) e) ∈ Ik := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
      have hsum : (∑ e ∈ c.support, Ideal.Quotient.mk Ik
          (MvPolynomial.C (c e) * infMonomial (p := p) e)) =
          prismStageBasisMap (p := p) ξ gLift k c := by
        rw [prismStageBasisMap, Finsupp.linearCombination_apply, Finsupp.sum]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [map_mul, Algebra.smul_def]
        rfl
      rw [hsum]
      exact hdiff
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨g, hg⟩ := hmem
    -- Pick `m ≥ k` above all variables appearing in `c.support`, `g.support`, `g n`, and `E_n`
    let sVars : Finset ℕ :=
      c.support.biUnion (fun e ↦ e.val.support) ∪
      g.support.biUnion (fun n ↦ (g n).vars ∪ Finset.range (n + 2))
    let m : ℕ := max k (sVars.sup id)
    have hkm : k ≤ m := le_max_left _ _
    have hlt_m : ∀ j ∈ sVars, j < m + 1 := fun j hj ↦
      Nat.lt_succ_of_le ((Finset.le_sup (f := id) hj).trans (le_max_right _ _))
    have hqm := hqm_props m hkm
    let qm : Fin (m + 1) → MvPolynomial (Fin (m + 1)) S₀ :=
      fun i ↦ trunc m (prismEqModP (p := p) ξ gLift i.val)
    let Ikm : Ideal (MvPolynomial (Fin (m + 1)) Rk) :=
      Ideal.span (Set.range fun i ↦ MvPolynomial.map mk_k (qm i))
    have hbi_m := nilpotent_basis_bijective (p := p) hξ₀ (m + 1) qm hqm.1 k
    -- Restrict `c` to `FinExp p (m + 1)`
    let a : FinExp p (m + 1) → Rk := fun e ↦ c (liftExp m e)
    -- Apply `truncK m` to `hg`
    have htrunc_hg : truncK m (∑ n ∈ g.support, g n •
        MvPolynomial.map mk_k (prismEqModP (p := p) ξ gLift n)) =
        truncK m (∑ e ∈ c.support, MvPolynomial.C (c e) * infMonomial (p := p) e) :=
      congrArg (truncK m) hg
    have hrhs_mem : truncK m (∑ e ∈ c.support, MvPolynomial.C (c e) * infMonomial (p := p) e) ∈
        Ikm := by
      rw [← htrunc_hg, map_sum]
      refine Ideal.sum_mem Ikm fun n hn ↦ ?_
      have hnm : n < m + 1 := hlt_m n (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_union_right _
          (Finset.mem_range.mpr (by omega))⟩))
      rw [smul_eq_mul, map_mul, htrunc_map]
      exact Ideal.mul_mem_left Ikm _ (Ideal.subset_span ⟨⟨n, hnm⟩, rfl⟩)
    have hlhs_eq : truncK m (∑ e ∈ c.support, MvPolynomial.C (c e) * infMonomial (p := p) e) =
        ∑ e : FinExp p (m + 1), MvPolynomial.C (a e) * finMonomial (p := p) e := by
      rw [map_sum]
      -- Every `e ∈ c.support` equals `liftExp m e'` for a unique `e'`
      have hsupp : ∀ e ∈ c.support, ∃ e' : FinExp p (m + 1), liftExp m e' = e := by
        intro e he
        refine ⟨fun i ↦ ⟨e.val i.val, e.property i.val⟩, Subtype.ext (Finsupp.ext fun j ↦ ?_)⟩
        by_cases hj : j < m + 1
        · exact Finsupp.embDomain_apply_self ⟨Fin.val, Fin.val_injective⟩ _ ⟨j, hj⟩
        · have hnot : j ∉ Set.range (Fin.val : Fin (m + 1) → ℕ) := by
            rintro ⟨i, rfl⟩; exact hj i.isLt
          rw [Finsupp.embDomain_of_notMem_range _ _ _ hnot]
          by_contra hne
          exact hj (hlt_m j (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨e, he, Finsupp.mem_support_iff.mpr (Ne.symm hne)⟩)))
      have hinj_liftExp : Function.Injective (liftExp m) := by
        intro e₁ e₂ h12
        funext i
        have hi := congrArg (fun x : InfExp p ↦ x.val i.val) h12
        have h1 : (liftExp m e₁).val i.val = (e₁ i : ℕ) :=
          Finsupp.embDomain_apply_self ⟨Fin.val, Fin.val_injective⟩ _ i
        have h2 : (liftExp m e₂).val i.val = (e₂ i : ℕ) :=
          Finsupp.embDomain_apply_self ⟨Fin.val, Fin.val_injective⟩ _ i
        rw [h1, h2] at hi
        exact Fin.ext hi
      rw [← Finset.sum_subset (Finset.subset_univ (c.support.preimage (liftExp m)
        (hinj_liftExp.injOn))) fun e' _ he' ↦ ?_]
      · refine Finset.sum_nbij' (fun e ↦ fun i ↦ ⟨e.val i.val, e.property i.val⟩) (liftExp m)
          (fun e he ↦ by
            rw [Finset.mem_preimage]
            obtain ⟨e', he'⟩ := hsupp e he
            have : (fun i : Fin (m + 1) ↦ (⟨e.val i.val, e.property i.val⟩ : Fin p)) = e' := by
              funext i; rw [← he']
              exact Fin.ext (Finsupp.embDomain_apply_self ⟨Fin.val, Fin.val_injective⟩ _ i)
            rw [this, he']; exact he)
          (fun e' he' ↦ Finset.mem_preimage.mp he')
          (fun e he ↦ by
            obtain ⟨e', he'⟩ := hsupp e he
            have : (fun i : Fin (m + 1) ↦ (⟨e.val i.val, e.property i.val⟩ : Fin p)) = e' := by
              funext i; rw [← he']
              exact Fin.ext (Finsupp.embDomain_apply_self ⟨Fin.val, Fin.val_injective⟩ _ i)
            rw [this, he'])
          (fun e' _ ↦ by
            funext i
            exact Fin.ext (Finsupp.embDomain_apply_self ⟨Fin.val, Fin.val_injective⟩ _ i))
          (fun e he ↦ ?_)
        obtain ⟨e', he'⟩ := hsupp e he
        have he'_eq : (fun i : Fin (m + 1) ↦ (⟨e.val i.val, e.property i.val⟩ : Fin p)) = e' := by
          funext i; rw [← he']
          exact Fin.ext (Finsupp.embDomain_apply_self ⟨Fin.val, Fin.val_injective⟩ _ i)
        have hte : truncK m (embK m (finMonomial (p := p) e')) = finMonomial (p := p) e' := by
          dsimp only [truncK, embK]
          rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
          exact htrunc_emb_id m (finMonomial (p := p) e')
        rw [he'_eq, ← he', map_mul, MvPolynomial.eval₂Hom_C, ← hemb_finMonomial, hte]
      · simp only [Finset.mem_preimage, Finsupp.mem_support_iff, not_not] at he'
        simp [a, he']
    rw [hlhs_eq] at hrhs_mem
    have ha_sum0 : (∑ e : FinExp p (m + 1), a e •
        Ideal.Quotient.mk Ikm (finMonomial (p := p) e)) = 0 := by
      have hq0 := Ideal.Quotient.eq_zero_iff_mem.mpr hrhs_mem
      rw [map_sum] at hq0
      have heq_s : (∑ e : FinExp p (m + 1), Ideal.Quotient.mk Ikm
          (MvPolynomial.C (a e) * finMonomial (p := p) e)) =
          ∑ e : FinExp p (m + 1), a e • Ideal.Quotient.mk Ikm (finMonomial (p := p) e) :=
        Finset.sum_congr rfl fun e _ ↦ by rw [map_mul, Algebra.smul_def]; rfl
      rw [← heq_s]
      exact hq0
    have ha0 : a = 0 := hbi_m.1 (by dsimp only; rw [ha_sum0]; simp)
    apply sub_eq_zero.mp
    ext e
    change c e = 0
    by_cases he : e ∈ c.support
    · obtain ⟨e', he'⟩ : ∃ e' : FinExp p (m + 1), liftExp m e' = e := by
        refine ⟨fun i ↦ ⟨e.val i.val, e.property i.val⟩, Subtype.ext (Finsupp.ext fun j ↦ ?_)⟩
        by_cases hj : j < m + 1
        · exact Finsupp.embDomain_apply_self ⟨Fin.val, Fin.val_injective⟩ _ ⟨j, hj⟩
        · have hnot : j ∉ Set.range (Fin.val : Fin (m + 1) → ℕ) := by
            rintro ⟨i, rfl⟩; exact hj i.isLt
          rw [Finsupp.embDomain_of_notMem_range _ _ _ hnot]
          by_contra hne
          exact hj (hlt_m j (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨e, he, Finsupp.mem_support_iff.mpr (Ne.symm hne)⟩)))
      rw [← he']
      exact congrFun ha0 e'
    · exact Finsupp.notMem_support_iff.mp he
  · -- Surjectivity of `prismStageBasisMap`
    intro y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    let m : ℕ := max k (f.vars.sup id)
    have hkm : k ≤ m := le_max_left _ _
    have hf_vars : f.vars ⊆ Finset.range (m + 1) := fun j hj ↦
      Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.le_sup (f := id) hj).trans (le_max_right _ _)))
    have hqm := hqm_props m hkm
    let qm : Fin (m + 1) → MvPolynomial (Fin (m + 1)) S₀ :=
      fun i ↦ trunc m (prismEqModP (p := p) ξ gLift i.val)
    let Ikm : Ideal (MvPolynomial (Fin (m + 1)) Rk) :=
      Ideal.span (Set.range fun i ↦ MvPolynomial.map mk_k (qm i))
    have hbi_m := nilpotent_basis_bijective (p := p) hξ₀ (m + 1) qm hqm.1 k
    obtain ⟨a, ha⟩ := hbi_m.2 (Ideal.Quotient.mk Ikm (truncK m f))
    dsimp only at ha
    -- Lift `a` along `liftExp m`
    let c : InfExp p →₀ Rk :=
      ∑ e : FinExp p (m + 1), Finsupp.single (liftExp m e) (a e)
    refine ⟨c, ?_⟩
    -- Map `ha` forward via `embK m` into `MvPolynomial ℕ Rk ⧸ Ik`
    have hmap : Ideal.Quotient.mk Ik (embK m (truncK m f)) =
        ∑ e : FinExp p (m + 1), a e • Ideal.Quotient.mk Ik (embK m (finMonomial (p := p) e)) := by
      have hdiff : (∑ e : FinExp p (m + 1), MvPolynomial.C (a e) * finMonomial (p := p) e) -
          truncK m f ∈ Ikm := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum]
        have : (∑ e : FinExp p (m + 1), Ideal.Quotient.mk Ikm
            (MvPolynomial.C (a e) * finMonomial (p := p) e)) =
            ∑ e : FinExp p (m + 1), a e • Ideal.Quotient.mk Ikm (finMonomial (p := p) e) :=
          Finset.sum_congr rfl fun e _ ↦ by rw [map_mul, Algebra.smul_def]; rfl
        rw [this, ha, sub_self]
      have hdiff_Ik : embK m ((∑ e : FinExp p (m + 1),
          MvPolynomial.C (a e) * finMonomial (p := p) e) - truncK m f) ∈ Ik := by
        refine Submodule.span_induction (p := fun x _ ↦ embK m x ∈ Ik)
          ?_ (by simp) (fun x y _ _ hx hy ↦ by rw [map_add]; exact Ik.add_mem hx hy)
          (fun x y _ hy ↦ by rw [smul_eq_mul, map_mul]; exact Ik.mul_mem_left _ hy) hdiff
        rintro _ ⟨i, rfl⟩
        rw [hqm.2 i]
        exact Ideal.subset_span ⟨i.val, rfl⟩
      have h0 := Ideal.Quotient.eq_zero_iff_mem.mpr hdiff_Ik
      rw [map_sub, map_sub, map_sum, map_sum] at h0
      have hsum : (∑ e : FinExp p (m + 1), Ideal.Quotient.mk Ik
          (embK m (MvPolynomial.C (a e) * finMonomial (p := p) e))) =
          ∑ e : FinExp p (m + 1), a e • Ideal.Quotient.mk Ik (embK m (finMonomial (p := p) e)) :=
        Finset.sum_congr rfl fun e _ ↦ by
          dsimp only [embK]
          rw [map_mul, map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
            MvPolynomial.rename_C, Algebra.smul_def]
          rfl
      rw [hsum, sub_eq_zero] at h0
      exact h0.symm
    have hemb_id : embK m (truncK m f) = f := by
      dsimp only [embK, truncK]
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      exact hemb_trunc_id m f hf_vars
    rw [hemb_id] at hmap
    rw [hmap]
    simp only [c, map_sum, prismStageBasisMap, Finsupp.linearCombination_single, hemb_finMonomial]
    rfl

end NilpotentBasis


end DirectSummand
