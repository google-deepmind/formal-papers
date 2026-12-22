module

public import PaperLib.GroupTheory.Perm.Bruhat
public import PaperLib.RepresentationTheory.HeckeAlgebra.QuiverHecke.DividedDifference
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Equivariant Schubert Classes on Complete Flag Manifolds

Double Schubert polynomials $\mathfrak{S}_w(x; -t)$ and torus-equivariant Schubert localization
classes $[X_w]_T$ and $[X^u]_T$ on the complete flag manifold $\mathrm{Fl}(n)$ over an arbitrary
commutative ring $R$, constructed from Matsumoto divided-difference operators
`PaperLib.MvPolynomial.permDividedDiff`.

## Main declarations

- `AlgebraicGeometry.EquivariantFlag.doubleStaircase`,
  `AlgebraicGeometry.EquivariantFlag.doubleSchubertPoly`,
  `AlgebraicGeometry.EquivariantFlag.doubleSchubertPoly_revPerm`,
  `AlgebraicGeometry.EquivariantFlag.doubleSchubertPoly_sub_map_rename_swap`,
  `AlgebraicGeometry.EquivariantFlag.map_doubleSchubertPoly`.
- `AlgebraicGeometry.EquivariantFlag.evalAtPerm`,
  `AlgebraicGeometry.EquivariantFlag.equivSchubertClass`,
  `AlgebraicGeometry.EquivariantFlag.equivOppSchubertClass`,
  `AlgebraicGeometry.EquivariantFlag.map_equivSchubertClass`,
  `AlgebraicGeometry.EquivariantFlag.map_equivOppSchubertClass`.
- `AlgebraicGeometry.EquivariantFlag.equivSchubertClass_sub_rename_swap`,
  `AlgebraicGeometry.EquivariantFlag.equivOppSchubertClass_sub_rename_swap`,
  `AlgebraicGeometry.EquivariantFlag.equivSchubertClass_revPerm`,
  `AlgebraicGeometry.EquivariantFlag.equivSchubertClass_eq_zero_of_not_bruhatLE`,
  `AlgebraicGeometry.EquivariantFlag.equivSchubertClass_self`,
  `AlgebraicGeometry.EquivariantFlag.equivSchubertClass_one`,
  `AlgebraicGeometry.EquivariantFlag.equivSchubertClass_self_ne_zero`,
  `AlgebraicGeometry.EquivariantFlag.equivSchubertClass_linearIndependent`,
  `AlgebraicGeometry.EquivariantFlag.equivSchubertClass_isHomogeneous`.
-/

@[expose] public section

namespace AlgebraicGeometry.EquivariantFlag

open TauCeti TauCeti.BraidGroup MvPolynomial PaperLib.MvPolynomial

/-! ### Section 1: Adjacent Index Reversal and Double Schubert Polynomials -/

section DoubleSchubert

variable {R : Type*} [CommRing R] {n : ℕ}

private lemma transposition_apply_transposition (r : Fin (n - 1)) (k : Fin n) :
    transposition r (transposition r k) = k := by
  rw [transposition_eq_swap, Equiv.swap_apply_self]

lemma rev_transposition (r : Fin (n - 1)) (k : Fin n) :
    (transposition r k).rev = transposition r.rev k.rev := by
  simpa [Equiv.Perm.mul_apply, Fin.revPerm_apply] using
    congrArg (· k) (TauCeti.BraidGroup.revPerm_mul_transposition r)

lemma transposition_mul_revPerm (r : Fin (n - 1)) :
    transposition r * (Fin.revPerm : Equiv.Perm (Fin n)) = Fin.revPerm * transposition r.rev := by
  have h := (revPerm_mul_transposition r.rev).symm
  rwa [Fin.rev_rev] at h

/-- Base-ring homomorphism `MvPolynomial.map φ` commutes with `swapDividedDiff`. -/
private lemma map_swapDividedDiff {S σ : Type*} [CommRing S] [DecidableEq σ]
    (φ : R →+* S) {a b : σ} (hab : a ≠ b) (f : MvPolynomial σ R) :
    MvPolynomial.map φ (swapDividedDiff hab f) = swapDividedDiff hab (MvPolynomial.map φ f) := by
  symm; rw [swapDividedDiff_eq_iff]
  have h := congrArg (MvPolynomial.map φ) (mul_swapDividedDiff hab f)
  simpa only [map_mul, map_sub, map_X, map_rename] using h

private lemma map_adjDividedDiff {S : Type*} [CommRing S]
    (φ : R →+* S) (r : Fin (n - 1)) (f : MvPolynomial (Fin n) R) :
    MvPolynomial.map φ (adjDividedDiff R r f) = adjDividedDiff S r (MvPolynomial.map φ f) :=
  map_swapDividedDiff φ (strand_ne_strandSucc r) f

private lemma map_permDividedDiff {S : Type*} [CommRing S]
    (φ : R →+* S) (w : Equiv.Perm (Fin n)) (f : MvPolynomial (Fin n) R) :
    MvPolynomial.map φ (permDividedDiff R w f) = permDividedDiff S w (MvPolynomial.map φ f) := by
  obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_isReduced w
  rw [permDividedDiff_wordProd hω, permDividedDiff_wordProd hω]
  clear hω
  induction ω generalizing f with
  | nil => simp
  | cons r ω ih =>
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    rw [map_adjDividedDiff, ih]

variable (R) in
/-- The double staircase polynomial $\prod_{i + j + 1 < n} (x_i + t_{n - 1 - j})$ in
`MvPolynomial (Fin n) (MvPolynomial (Fin n) R)`, representing the top double Schubert polynomial
$\mathfrak{S}_{w_0}(x; -t)$. -/
noncomputable def doubleStaircase (n : ℕ) : MvPolynomial (Fin n) (MvPolynomial (Fin n) R) :=
  ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.val + j.val + 1 < n),
    (X i + C (X j.rev))

/-- Definitional unfolding of `doubleStaircase`. -/
lemma doubleStaircase_def (n : ℕ) :
    doubleStaircase R n =
      ∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.val + j.val + 1 < n),
        (X i + C (X j.rev)) := rfl

/-- Product form of `doubleStaircase` indexed by pairs `i < k`. -/
private lemma doubleStaircase_eq_prod_lt (n : ℕ) :
    doubleStaircase R n =
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), (X p.1 + C (X p.2)) := by
  rw [doubleStaircase_def]
  have h1 : ∀ i : Fin n,
      (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i.val + j.val + 1 < n),
        (X i + C (X j.rev) : MvPolynomial (Fin n) (MvPolynomial (Fin n) R))) =
      ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i < k), (X i + C (X k)) := fun i ↦ by
    refine Finset.prod_bij (fun j _ ↦ j.rev) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact Fin.lt_def.mpr (by simp [Fin.val_rev]; omega)
    · intro j₁ _ j₂ _ h; exact Fin.rev_injective h
    · intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hk
      refine ⟨k.rev, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.rev_rev k⟩
      simp [Fin.val_rev]; omega
    · intro _ _; rfl
  simp_rw [h1]
  rw [Finset.prod_filter, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun i _ ↦ Finset.prod_filter _ _

/-- Key symmetry of `doubleStaircase`: the `t`-swap difference equals `(t_{r+1} - t_r) * ∂_r^x`. -/
private lemma doubleStaircase_sub_map_rename_swap (r : Fin (n - 1)) :
    doubleStaircase R n -
        MvPolynomial.map (rename (transposition r)).toRingHom (doubleStaircase R n) =
      C (X (strandSucc r) - X (strand r)) * adjDividedDiff _ r (doubleStaircase R n) := by
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
  let p₀ : Fin n × Fin n := (strand r, strandSucc r)
  have hp₀ : p₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
    simp [p₀, Fin.lt_def, val_strand, val_strandSucc]⟩
  let Q : MvPolynomial (Fin n) (MvPolynomial (Fin n) R) :=
    ∏ p ∈ S.erase p₀, (X p.1 + C (X p.2))
  have hds : doubleStaircase R n = (X (strand r) + C (X (strandSucc r))) * Q := by
    rw [doubleStaircase_eq_prod_lt, ← Finset.mul_prod_erase S _ hp₀]
  have hQ_t : MvPolynomial.map (rename (transposition r)).toRingHom Q = Q := by
    rw [map_prod]
    refine Finset.prod_bij (fun p _ ↦ (p.1, transposition r p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_erase, S, Finset.mem_filter, Finset.mem_univ, true_and, p₀] at hp ⊢
      constructor
      · intro heq
        have h1 : p.1 = strand r := congrArg Prod.fst heq
        have h2 : transposition r p.2 = strandSucc r := congrArg Prod.snd heq
        have hp2 : p.2 = strand r := by
          have := congrArg (transposition r) h2
          simpa [transposition_eq_swap] using this
        exact absurd (h1 ▸ hp2 ▸ hp.2) (lt_irrefl _)
      · rw [Fin.lt_def, val_transposition_apply]; split_ifs with h1 h2
        · have : p.1.val < p.2.val := hp.2; omega
        · have : p.1.val < p.2.val := hp.2
          have hne : p.1 ≠ strand r := fun h ↦
            hp.1 (Prod.ext h (Fin.ext (by simp [val_strandSucc, h2])))
          have : p.1.val ≠ r.val := fun hv ↦ hne (Fin.ext (by simp [val_strand, hv]))
          omega
        · exact hp.2
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      rw [Prod.mk.injEq] at h
      exact Prod.ext h.1 ((transposition r).injective h.2)
    · intro q hq
      refine ⟨(q.1, transposition r q.2), ?_,
        Prod.ext rfl (transposition_apply_transposition r q.2)⟩
      simp only [Finset.mem_erase, S, Finset.mem_filter, Finset.mem_univ, true_and, p₀] at hq ⊢
      constructor
      · intro heq
        have h1 : q.1 = strand r := congrArg Prod.fst heq
        have h2 : transposition r q.2 = strandSucc r := congrArg Prod.snd heq
        have hq2 : q.2 = strand r := by
          have := congrArg (transposition r) h2
          simpa [transposition_eq_swap] using this
        exact absurd (h1 ▸ hq2 ▸ hq.2) (lt_irrefl _)
      · rw [Fin.lt_def, val_transposition_apply]; split_ifs with h1 h2
        · have : q.1.val < q.2.val := hq.2; omega
        · have : q.1.val < q.2.val := hq.2
          have hne : q.1 ≠ strand r := fun h ↦
            hq.1 (Prod.ext h (Fin.ext (by simp [val_strandSucc, h2])))
          have : q.1.val ≠ r.val := fun hv ↦ hne (Fin.ext (by simp [val_strand, hv]))
          omega
        · exact hq.2
    · intro p _; simp [map_add, map_X, map_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X]
  have hQ_x : rename (transposition r) Q = Q := by
    rw [map_prod]
    refine Finset.prod_bij (fun p _ ↦ (transposition r p.1, p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_erase, S, Finset.mem_filter, Finset.mem_univ, true_and, p₀] at hp ⊢
      constructor
      · intro heq
        have h1 : transposition r p.1 = strand r := congrArg Prod.fst heq
        have h2 : p.2 = strandSucc r := congrArg Prod.snd heq
        have hp1 : p.1 = strandSucc r := by
          have := congrArg (transposition r) h1
          simpa [transposition_eq_swap] using this
        exact absurd (hp1 ▸ h2 ▸ hp.2) (lt_irrefl _)
      · rw [Fin.lt_def, val_transposition_apply]; split_ifs with h1 h2
        · have : p.1.val < p.2.val := hp.2
          have hne : p.2 ≠ strandSucc r := fun h ↦
            hp.1 (Prod.ext (Fin.ext (by simp [val_strand, h1])) h)
          have : p.2.val ≠ r.val + 1 := fun hv ↦ hne (Fin.ext (by simp [val_strandSucc, hv]))
          omega
        · have : p.1.val < p.2.val := hp.2; omega
        · exact hp.2
    · intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ h
      rw [Prod.mk.injEq] at h
      exact Prod.ext ((transposition r).injective h.1) h.2
    · intro q hq
      refine ⟨(transposition r q.1, q.2), ?_,
        Prod.ext (transposition_apply_transposition r q.1) rfl⟩
      simp only [Finset.mem_erase, S, Finset.mem_filter, Finset.mem_univ, true_and, p₀] at hq ⊢
      constructor
      · intro heq
        have h1 : transposition r q.1 = strand r := congrArg Prod.fst heq
        have h2 : q.2 = strandSucc r := congrArg Prod.snd heq
        have hq1 : q.1 = strandSucc r := by
          have := congrArg (transposition r) h1
          simpa [transposition_eq_swap] using this
        exact absurd (hq1 ▸ h2 ▸ hq.2) (lt_irrefl _)
      · rw [Fin.lt_def, val_transposition_apply]; split_ifs with h1 h2
        · have : q.1.val < q.2.val := hq.2
          have hne : q.2 ≠ strandSucc r := fun h ↦
            hq.1 (Prod.ext (Fin.ext (by simp [val_strand, h1])) h)
          have : q.2.val ≠ r.val + 1 := fun hv ↦ hne (Fin.ext (by simp [val_strandSucc, hv]))
          omega
        · have : q.1.val < q.2.val := hq.2; omega
        · exact hq.2
    · intro p _; simp [map_add, rename_X]
  have hadj : adjDividedDiff _ r (doubleStaircase R n) = Q := by
    rw [adjDividedDiff_eq_iff, hds, map_mul, hQ_x, map_add, rename_X, rename_C,
      transposition_eq_swap, Equiv.swap_apply_left]
    ring
  rw [hadj, hds, map_mul, hQ_t, map_add, map_X, map_C, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, rename_X, transposition_eq_swap, Equiv.swap_apply_right, map_sub]
  ring

variable (R) in
/-- The **double Schubert polynomial** $\mathfrak{S}_w(x; -t) = \partial_{w^{-1} w_0} \Delta_n$
in `MvPolynomial (Fin n) (MvPolynomial (Fin n) R)`. -/
noncomputable def doubleSchubertPoly (w : Equiv.Perm (Fin n)) :
    MvPolynomial (Fin n) (MvPolynomial (Fin n) R) :=
  permDividedDiff (MvPolynomial (Fin n) R) (w⁻¹ * Fin.revPerm) (doubleStaircase R n)

/-- Definitional unfolding of `doubleSchubertPoly`. -/
lemma doubleSchubertPoly_def (w : Equiv.Perm (Fin n)) :
    doubleSchubertPoly R w =
      permDividedDiff (MvPolynomial (Fin n) R) (w⁻¹ * Fin.revPerm) (doubleStaircase R n) := rfl

@[simp, grind =]
theorem doubleSchubertPoly_revPerm :
    doubleSchubertPoly R (Fin.revPerm : Equiv.Perm (Fin n)) = doubleStaircase R n := by
  rw [doubleSchubertPoly_def, (Equiv.Perm.isLongest_revPerm n).inv_eq,
    (Equiv.Perm.isLongest_revPerm n).mul_self, permDividedDiff_one, one_apply_eq_self]

/-- Key `t`-divided-difference formula for double Schubert polynomials:
$\mathfrak{S}_w - s_r^t(\mathfrak{S}_w) =
[\ell(s_{r'} w) < \ell(w)] (t_{r+1} - t_r) \mathfrak{S}_{s_{r'} w}$. -/
theorem doubleSchubertPoly_sub_map_rename_swap (w : Equiv.Perm (Fin n)) (r : Fin (n - 1)) :
    doubleSchubertPoly R w -
        MvPolynomial.map (rename (transposition r)).toRingHom (doubleSchubertPoly R w) =
      if (permCoxeterSystem n).length (transposition r.rev * w) < (permCoxeterSystem n).length w
      then C (X (strandSucc r) - X (strand r)) * doubleSchubertPoly R (transposition r.rev * w)
      else 0 := by
  rw [doubleSchubertPoly_def, map_permDividedDiff, ← map_sub,
    doubleStaircase_sub_map_rename_swap, ← smul_eq_C_mul, LinearMap.map_smul, smul_eq_C_mul,
    ← permDividedDiff_transposition, ← mul_apply_eq_comp]
  have hw0 := Equiv.Perm.isLongest_revPerm n
  have hcomp : (permCoxeterSystem n).length (w⁻¹ * Fin.revPerm) +
      (permCoxeterSystem n).length w =
      (permCoxeterSystem n).length (Fin.revPerm : Equiv.Perm (Fin n)) := by
    have := hw0.length_mul_add_length w⁻¹; rwa [(permCoxeterSystem n).length_inv] at this
  have hprod : w⁻¹ * Fin.revPerm * transposition r = (transposition r.rev * w)⁻¹ * Fin.revPerm := by
    rw [mul_assoc, revPerm_mul_transposition, ← mul_assoc, mul_inv_rev,
      show (transposition r.rev)⁻¹ = transposition r.rev from
        inv_eq_of_mul_eq_one_right (transposition_mul_self _)]
  have hcomp' : (permCoxeterSystem n).length ((transposition r.rev * w)⁻¹ * Fin.revPerm) +
      (permCoxeterSystem n).length (transposition r.rev * w) =
      (permCoxeterSystem n).length (Fin.revPerm : Equiv.Perm (Fin n)) := by
    have := hw0.length_mul_add_length (transposition r.rev * w)⁻¹
    rwa [(permCoxeterSystem n).length_inv] at this
  have htr_len : (permCoxeterSystem n).length (transposition r) = 1 := by
    rw [← permCoxeterSystem_simple, (permCoxeterSystem n).length_simple]
  split_ifs with hlt
  · have hdesc : (permCoxeterSystem n).IsLeftDescent w r.rev := by
      simpa only [CoxeterSystem.IsLeftDescent, permCoxeterSystem_simple] using hlt
    have hlen_step : (permCoxeterSystem n).length (transposition r.rev * w) + 1 =
        (permCoxeterSystem n).length w := by
      simpa only [permCoxeterSystem_simple] using (permCoxeterSystem n).isLeftDescent_iff.mp hdesc
    have hadd : (permCoxeterSystem n).length (w⁻¹ * Fin.revPerm * transposition r) =
        (permCoxeterSystem n).length (w⁻¹ * Fin.revPerm) +
          (permCoxeterSystem n).length (transposition r) := by
      rw [hprod, htr_len]; omega
    rw [permDividedDiff_mul_of_length_add hadd, hprod, ← doubleSchubertPoly_def]
  · have hndesc : ¬ (permCoxeterSystem n).IsLeftDescent w r.rev := by
      simpa only [CoxeterSystem.IsLeftDescent, permCoxeterSystem_simple] using hlt
    have hlen_step : (permCoxeterSystem n).length (transposition r.rev * w) =
        (permCoxeterSystem n).length w + 1 := by
      simpa only [permCoxeterSystem_simple] using
        (permCoxeterSystem n).not_isLeftDescent_iff.mp hndesc
    have hlt' : (permCoxeterSystem n).length (w⁻¹ * Fin.revPerm * transposition r) <
        (permCoxeterSystem n).length (w⁻¹ * Fin.revPerm) +
          (permCoxeterSystem n).length (transposition r) := by
      rw [hprod, htr_len]; omega
    rw [permDividedDiff_mul_eq_zero_of_length_lt hlt', LinearMap.zero_apply, mul_zero]

/-- Base change of `doubleStaircase` under a ring homomorphism. -/
private lemma map_doubleStaircase {S : Type*} [CommRing S] (φ : R →+* S) (n : ℕ) :
    MvPolynomial.map (MvPolynomial.map φ) (doubleStaircase R n) = doubleStaircase S n := by
  simp only [doubleStaircase_def, map_prod, map_add, map_X, map_C]

/-- Base change of `doubleSchubertPoly` under a ring homomorphism. -/
theorem map_doubleSchubertPoly {S : Type*} [CommRing S] (φ : R →+* S) (w : Equiv.Perm (Fin n)) :
    MvPolynomial.map (MvPolynomial.map φ) (doubleSchubertPoly R w) = doubleSchubertPoly S w := by
  rw [doubleSchubertPoly_def, doubleSchubertPoly_def, map_permDividedDiff, map_doubleStaircase]

variable (R) in
/-- Fixed-point evaluation algebra homomorphism at `v : Equiv.Perm (Fin n)`, substituting
$x_i \mapsto -t_{\mathrm{rev}(v(i))}$ over `MvPolynomial (Fin n) R`. -/
noncomputable def evalAtPerm (v : Equiv.Perm (Fin n)) :
    MvPolynomial (Fin n) (MvPolynomial (Fin n) R) →ₐ[MvPolynomial (Fin n) R]
      MvPolynomial (Fin n) R :=
  aeval (fun i : Fin n ↦ -(X (v i).rev : MvPolynomial (Fin n) R))

/-- Definitional unfolding of `evalAtPerm`. -/
lemma evalAtPerm_def (v : Equiv.Perm (Fin n)) :
    evalAtPerm R v = aeval (fun i : Fin n ↦ -(X (v i).rev : MvPolynomial (Fin n) R)) := rfl

@[simp, grind =]
lemma evalAtPerm_X (v : Equiv.Perm (Fin n)) (i : Fin n) :
    evalAtPerm R v (X i) = -X (v i).rev := by
  rw [evalAtPerm_def, aeval_X]

@[grind =]
lemma evalAtPerm_C (v : Equiv.Perm (Fin n)) (p : MvPolynomial (Fin n) R) :
    evalAtPerm R v (C p) = p := by
  rw [evalAtPerm_def, aeval_C]; rfl

/-- Equivariance of `evalAtPerm` under swapping torus parameters `t_r ↔ t_{r+1}`. -/
private lemma evalAtPerm_map_rename_swap (v : Equiv.Perm (Fin n)) (r : Fin (n - 1))
    (P : MvPolynomial (Fin n) (MvPolynomial (Fin n) R)) :
    evalAtPerm R v (MvPolynomial.map (rename (transposition r)).toRingHom P) =
      rename (transposition r) (evalAtPerm R (transposition r.rev * v) P) := by
  induction P using MvPolynomial.induction_on with
  | C p => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, map_X, evalAtPerm_X, map_neg, rename_X, Equiv.Perm.mul_apply,
      rev_transposition, Fin.rev_rev, transposition_apply_transposition]

/-- Base change of `evalAtPerm` under a ring homomorphism `φ : R →+* S`. -/
private lemma map_evalAtPerm {S : Type*} [CommRing S] (φ : R →+* S) (v : Equiv.Perm (Fin n))
    (P : MvPolynomial (Fin n) (MvPolynomial (Fin n) R)) :
    MvPolynomial.map φ (evalAtPerm R v P) =
      evalAtPerm S v (MvPolynomial.map (MvPolynomial.map φ) P) := by
  induction P using MvPolynomial.induction_on with
  | C p => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, map_X, evalAtPerm_X, map_neg]

variable (R) in
/-- The **equivariant Schubert localization class** $[X_w]_T$ in $H^*_T(\mathrm{Fl}(n); R)$,
represented as a function on $T$-fixed points `v : Equiv.Perm (Fin n)` with values in
`MvPolynomial (Fin n) R`. -/
noncomputable def equivSchubertClass (w : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) → MvPolynomial (Fin n) R :=
  fun v ↦ evalAtPerm R v (doubleSchubertPoly R w)

/-- Definitional unfolding of `equivSchubertClass`. -/
lemma equivSchubertClass_def (w v : Equiv.Perm (Fin n)) :
    equivSchubertClass R w v = evalAtPerm R v (doubleSchubertPoly R w) := rfl

/-- Base change of `equivSchubertClass` under a ring homomorphism. -/
theorem map_equivSchubertClass {S : Type*} [CommRing S] (φ : R →+* S)
    (w v : Equiv.Perm (Fin n)) :
    MvPolynomial.map φ (equivSchubertClass R w v) = equivSchubertClass S w v := by
  rw [equivSchubertClass_def, equivSchubertClass_def, map_evalAtPerm, map_doubleSchubertPoly]

variable (R) in
/-- The **opposite equivariant Schubert localization class** $[X^u]_T$ in
$H^*_T(\mathrm{Fl}(n); R)$, defined by reversing the torus weights and left-multiplying by $w_0$. -/
noncomputable def equivOppSchubertClass (u : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin n) → MvPolynomial (Fin n) R :=
  fun v ↦ rename Fin.rev (equivSchubertClass R (Fin.revPerm * u) (Fin.revPerm * v))

/-- Definitional unfolding of `equivOppSchubertClass`. -/
lemma equivOppSchubertClass_def (u v : Equiv.Perm (Fin n)) :
    equivOppSchubertClass R u v =
      rename Fin.rev (equivSchubertClass R (Fin.revPerm * u) (Fin.revPerm * v)) := rfl

/-- Base change of `equivOppSchubertClass` under a ring homomorphism. -/
theorem map_equivOppSchubertClass {S : Type*} [CommRing S] (φ : R →+* S)
    (u v : Equiv.Perm (Fin n)) :
    MvPolynomial.map φ (equivOppSchubertClass R u v) = equivOppSchubertClass S u v := by
  rw [equivOppSchubertClass_def, equivOppSchubertClass_def, map_rename, map_equivSchubertClass]

/-- **Left divided-difference identity for `[X_w]_T`**:
$[X_w]_T(v) - s_r([X_w]_T(s_{r'} v)) =
[\ell(s_{r'} w) < \ell(w)](t_{r+1} - t_r)[X_{s_{r'} w}]_T(v)$. -/
theorem equivSchubertClass_sub_rename_swap (w v : Equiv.Perm (Fin n)) (r : Fin (n - 1)) :
    equivSchubertClass R w v -
        rename (transposition r) (equivSchubertClass R w (transposition r.rev * v)) =
      if (permCoxeterSystem n).length (transposition r.rev * w) < (permCoxeterSystem n).length w
      then (X (strandSucc r) - X (strand r)) * equivSchubertClass R (transposition r.rev * w) v
      else 0 := by
  rw [equivSchubertClass_def, equivSchubertClass_def, ← evalAtPerm_map_rename_swap, ← map_sub,
    doubleSchubertPoly_sub_map_rename_swap]
  split_ifs
  · rw [map_mul, evalAtPerm_C, equivSchubertClass_def]
  · rw [map_zero]

/-- **Left divided-difference identity for `[X^u]_T`**:
$[X^u]_T(v) - s_r([X^u]_T(s_{r'} v)) =
[\ell(u) < \ell(s_{r'} u)](t_r - t_{r+1})[X^{s_{r'} u}]_T(v)$. -/
theorem equivOppSchubertClass_sub_rename_swap (u v : Equiv.Perm (Fin n)) (r : Fin (n - 1)) :
    equivOppSchubertClass R u v -
        rename (transposition r) (equivOppSchubertClass R u (transposition r.rev * v)) =
      if (permCoxeterSystem n).length u < (permCoxeterSystem n).length (transposition r.rev * u)
      then (X (strand r) - X (strandSucc r)) * equivOppSchubertClass R (transposition r.rev * u) v
      else 0 := by
  rw [equivOppSchubertClass_def, equivOppSchubertClass_def]
  have hcomm : (transposition r ∘ Fin.rev : Fin n → Fin n) = Fin.rev ∘ transposition r.rev :=
    funext fun k ↦ by
      simp only [Function.comp_apply]
      have h := (rev_transposition r.rev k).symm
      rwa [Fin.rev_rev] at h
  rw [rename_rename, hcomm, ← rename_rename, ← map_sub]
  have hv : (Fin.revPerm : Equiv.Perm (Fin n)) * (transposition r.rev * v) =
      transposition r * (Fin.revPerm * v) := by
    rw [← mul_assoc, revPerm_mul_transposition, Fin.rev_rev, mul_assoc]
  rw [hv]
  have hstep := equivSchubertClass_sub_rename_swap (R := R)
    (Fin.revPerm * u) (Fin.revPerm * v) r.rev
  rw [Fin.rev_rev] at hstep
  rw [hstep]
  have hw0 := Equiv.Perm.isLongest_revPerm n
  have hlu : (permCoxeterSystem n).length (transposition r * (Fin.revPerm * u)) <
      (permCoxeterSystem n).length (Fin.revPerm * u) ↔
      (permCoxeterSystem n).length u < (permCoxeterSystem n).length (transposition r.rev * u) := by
    have h1 := hw0.length_mul_left_add_length u
    have h2 := hw0.length_mul_left_add_length (transposition r.rev * u)
    have hmul : transposition r * (Fin.revPerm * u) = Fin.revPerm * (transposition r.rev * u) := by
      rw [← mul_assoc, transposition_mul_revPerm, mul_assoc]
    rw [hmul]; omega
  by_cases h1 : (permCoxeterSystem n).length (transposition r * (Fin.revPerm * u)) <
      (permCoxeterSystem n).length (Fin.revPerm * u)
  · rw [ite_eq_left h1, ite_eq_left (hlu.mp h1), map_mul, map_sub, rename_X, rename_X,
      strandSucc_rev, strand_rev, Fin.rev_rev, Fin.rev_rev,
      show transposition r * (Fin.revPerm * u) = Fin.revPerm * (transposition r.rev * u) by
        rw [← mul_assoc, transposition_mul_revPerm, mul_assoc],
      ← equivOppSchubertClass_def]
  · rw [ite_eq_right h1, ite_eq_right (fun h2 ↦ h1 (hlu.mpr h2)), map_zero]

/-- Top equivariant Schubert class $[X_{w_0}]_T(v)$ is supported solely at $v = w_0$ with value
$\prod_{i < j} (t_j - t_i)$. -/
theorem equivSchubertClass_revPerm (v : Equiv.Perm (Fin n)) :
    equivSchubertClass R Fin.revPerm v =
      if v = Fin.revPerm then
        ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2), (X p.2 - X p.1)
      else 0 := by
  rw [equivSchubertClass_def, doubleSchubertPoly_revPerm, doubleStaircase_eq_prod_lt, map_prod]
  split_ifs with hv
  · subst hv
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    simp [map_add, evalAtPerm_X, sub_eq_neg_add]
  · have hex : ∃ i : Fin n, i < (v i).rev := by
      by_contra hnot; push Not at hnot
      have hle : ∀ i : Fin n, (v i).rev.val ≤ i.val := fun i ↦ hnot i
      have hsum : ∑ i : Fin n, (v i).rev.val = ∑ i : Fin n, i.val :=
        Fintype.sum_equiv (v.trans Fin.revPerm) _ _ fun _ ↦ rfl
      have heq : ∀ i ∈ Finset.univ, (v i).rev.val = i.val :=
        (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ hle i)).mp hsum
      apply hv; ext i
      have h1 := heq i (Finset.mem_univ i)
      have h2 : (v i).rev = i := Fin.ext h1
      have h3 : v i = i.rev := by simpa using congrArg Fin.rev h2
      simpa [Fin.revPerm_apply, Fin.val_rev] using congrArg Fin.val h3
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (i := (i, (v i).rev))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩) ?_
    simp [map_add, evalAtPerm_X]

/-- Helper for downward induction from `Fin.revPerm`: pick a left ascent `s_{r.rev}` of `w ≠ w₀`. -/
lemma exists_leftAscent_of_ne_revPerm {w : Equiv.Perm (Fin n)} (hw : w ≠ Fin.revPerm) :
    ∃ r : Fin (n - 1),
      (permCoxeterSystem n).length (transposition r.rev * w) =
        (permCoxeterSystem n).length w + 1 := by
  have hw0 := Equiv.Perm.isLongest_revPerm n
  have hne_one : (Fin.revPerm : Equiv.Perm (Fin n)) * w ≠ 1 := fun h1 ↦
    hw <| by
      have := congrArg ((Fin.revPerm : Equiv.Perm (Fin n)) * ·) h1
      simpa [← mul_assoc, hw0.mul_self] using this
  obtain ⟨r, hr⟩ := (permCoxeterSystem n).exists_leftDescent_of_ne_one hne_one
  refine ⟨r, ?_⟩
  have hdesc := (permCoxeterSystem n).isLeftDescent_iff.mp hr
  rw [permCoxeterSystem_simple] at hdesc
  have hmul : transposition r * (Fin.revPerm * w) =
      Fin.revPerm * (transposition r.rev * w) := by
    rw [← mul_assoc, transposition_mul_revPerm, mul_assoc]
  have h1 := hw0.length_mul_left_add_length w
  have h2 := hw0.length_mul_left_add_length (transposition r.rev * w)
  rw [hmul] at hdesc; omega

/-- Helper: if `ℓ(w) = ℓ(w₀)`, then `w = w₀`. -/
lemma eq_revPerm_of_length_eq {w : Equiv.Perm (Fin n)}
    (h : (permCoxeterSystem n).length w =
      (permCoxeterSystem n).length (Fin.revPerm : Equiv.Perm (Fin n))) :
    w = Fin.revPerm := by
  have hw0 := Equiv.Perm.isLongest_revPerm n
  have := hw0.length_mul_add_length w
  have h0 : (permCoxeterSystem n).length (w * Fin.revPerm) = 0 := by omega
  have h1 : w * Fin.revPerm = 1 := (permCoxeterSystem n).length_eq_zero_iff.mp h0
  have hmul := congrArg (· * (Fin.revPerm : Equiv.Perm (Fin n))) h1
  simpa [mul_assoc, hw0.mul_self] using hmul

private lemma exists_leftAscent_step {w : Equiv.Perm (Fin n)} {d : ℕ}
    (hd : (permCoxeterSystem n).length (Fin.revPerm : Equiv.Perm (Fin n)) -
      (permCoxeterSystem n).length w = d + 1) :
    ∃ r : Fin (n - 1),
      let w' := transposition r.rev * w
      (permCoxeterSystem n).length w' = (permCoxeterSystem n).length w + 1 ∧
      (permCoxeterSystem n).length (Fin.revPerm : Equiv.Perm (Fin n)) -
        (permCoxeterSystem n).length w' = d ∧
      ∀ v : Equiv.Perm (Fin n),
        equivSchubertClass R w' v -
            rename (transposition r) (equivSchubertClass R w' (transposition r.rev * v)) =
          (X (strandSucc r) - X (strand r)) * equivSchubertClass R w v := by
  have hw_ne : w ≠ Fin.revPerm := fun heq ↦ by subst heq; omega
  obtain ⟨r, hlen_w'⟩ := exists_leftAscent_of_ne_revPerm hw_ne
  refine ⟨r, hlen_w', by omega, fun v ↦ ?_⟩
  set w' := transposition r.rev * w
  have hcancel : transposition r.rev * w' = w := by
    simp [w', ← mul_assoc, transposition_mul_self]
  have hlt : (permCoxeterSystem n).length (transposition r.rev * w') <
      (permCoxeterSystem n).length w' := by
    rw [hcancel]; omega
  have hstep := equivSchubertClass_sub_rename_swap (R := R) w' v r
  rw [ite_eq_left hlt, hcancel] at hstep
  exact hstep

/-- **Bruhat vanishing**: if $w \not\le v$ in strong Bruhat order, then $[X_w]_T(v) = 0$. -/
theorem equivSchubertClass_eq_zero_of_not_bruhatLE {w v : Equiv.Perm (Fin n)}
    (h : ¬ (permCoxeterSystem n).BruhatLE w v) :
    equivSchubertClass R w v = 0 := by
  have hw0 := Equiv.Perm.isLongest_revPerm n
  suffices ∀ d : ℕ, ∀ w v : Equiv.Perm (Fin n),
      (permCoxeterSystem n).length (Fin.revPerm : Equiv.Perm (Fin n)) -
        (permCoxeterSystem n).length w = d →
      ¬ (permCoxeterSystem n).BruhatLE w v → equivSchubertClass R w v = 0 from
    this _ w v rfl h
  intro d
  induction d with
  | zero =>
    intro w v hd hnot
    have hw : w = Fin.revPerm := eq_revPerm_of_length_eq (by have := hw0.length_le w; omega)
    subst hw
    rw [equivSchubertClass_revPerm]
    have hne : v ≠ Fin.revPerm := fun heq ↦ hnot (heq ▸ (permCoxeterSystem n).bruhatLE_refl _)
    simp [hne]
  | succ d ih =>
    intro w v hd hnot
    obtain ⟨r, hlen_w', hd', hstep_all⟩ := exists_leftAscent_step (R := R) hd
    set w' := transposition r.rev * w
    have hstep := hstep_all v
    have hnot1 : ¬ (permCoxeterSystem n).BruhatLE w' v := fun hle ↦
      hnot <| by
        have hstep_w : (permCoxeterSystem n).BruhatLE w w' := by
          have hbs := ((permCoxeterSystem n).bruhatStep_simple_mul r.rev (by
            rw [permCoxeterSystem_simple]
            exact Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) hlen_w'.symm)).bruhatLE
          rwa [permCoxeterSystem_simple] at hbs
        exact hstep_w.trans hle
    have hnot2 : ¬ (permCoxeterSystem n).BruhatLE w' (transposition r.rev * v) := fun hle ↦ by
      have hdesc_w' : (permCoxeterSystem n).IsLeftDescent w' r.rev := by
        rw [CoxeterSystem.IsLeftDescent, permCoxeterSystem_simple]
        have hc : transposition r.rev * w' = w := by simp [w', ← mul_assoc, transposition_mul_self]
        rw [hc]; omega
      have hle' := hle.simple_mul_simple_mul_of_isLeftDescent hdesc_w'
      simp only [permCoxeterSystem_simple, w', ← mul_assoc, transposition_mul_self, one_mul] at hle'
      exact hnot hle'
    rw [ih w' v hd' hnot1, ih w' (transposition r.rev * v) hd' hnot2, map_zero, sub_self] at hstep
    exact isLeftRegular_X_sub_X (strand_ne_strandSucc r).symm (by
      change (X (strandSucc r) - X (strand r)) * equivSchubertClass R w v =
        (X (strandSucc r) - X (strand r)) * 0
      rw [mul_zero]; exact hstep.symm)

/-- **Diagonal restriction formula**:
$[X_w]_T(w) = \prod_{a < b,\, w(b) < w(a)} (t_{\mathrm{rev}(w(b))} - t_{\mathrm{rev}(w(a))})$. -/
theorem equivSchubertClass_self (w : Equiv.Perm (Fin n)) :
    equivSchubertClass R w w =
      ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ w p.2 < w p.1),
        (X (w p.2).rev - X (w p.1).rev) := by
  have hw0 := Equiv.Perm.isLongest_revPerm n
  suffices ∀ d : ℕ, ∀ w : Equiv.Perm (Fin n),
      (permCoxeterSystem n).length (Fin.revPerm : Equiv.Perm (Fin n)) -
        (permCoxeterSystem n).length w = d →
      equivSchubertClass R w w =
        ∏ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ w p.2 < w p.1),
          (X (w p.2).rev - X (w p.1).rev) from
    this _ w rfl
  intro d
  induction d with
  | zero =>
    intro w hd
    have hw : w = Fin.revPerm := eq_revPerm_of_length_eq (by have := hw0.length_le w; omega)
    subst hw
    rw [equivSchubertClass_revPerm, ite_eq_left rfl]
    have hfilt : (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ Fin.revPerm p.2 < Fin.revPerm p.1) =
        Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 :=
      Finset.filter_congr fun p _ ↦ by simp
    rw [hfilt]
    exact Finset.prod_congr rfl fun p _ ↦ by simp
  | succ d ih =>
    intro w hd
    obtain ⟨r, hlen_w', hd', hstep_all⟩ := exists_leftAscent_step (R := R) hd
    set w' := transposition r.rev * w
    have hstep := hstep_all w
    have hnot : ¬ (permCoxeterSystem n).BruhatLE w' w := fun hle ↦ by
      have := hle.length_le; omega
    rw [equivSchubertClass_eq_zero_of_not_bruhatLE hnot, zero_sub] at hstep
    have hself_w' := ih w' hd'
    rw [hself_w', map_prod] at hstep
    have hpos_pair : w⁻¹ (strand r.rev) < w⁻¹ (strandSucc r.rev) := by
      have hndesc : ¬ (permCoxeterSystem n).IsLeftDescent w r.rev := by
        rw [CoxeterSystem.not_isLeftDescent_iff, permCoxeterSystem_simple]; exact hlen_w'
      rw [isLeftDescent_permCoxeterSystem_iff] at hndesc
      exact lt_of_le_of_ne (not_lt.mp hndesc) (w⁻¹.injective.ne (strand_ne_strandSucc r.rev))
    let p₀ : Fin n × Fin n := (w⁻¹ (strand r.rev), w⁻¹ (strandSucc r.rev))
    let S' : Finset (Fin n × Fin n) :=
      Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ w' p.2 < w' p.1
    let S : Finset (Fin n × Fin n) :=
      Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ w p.2 < w p.1
    have hp₀S' : p₀ ∈ S' := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos_pair, ?_⟩
      have h1 : w' p₀.1 = strandSucc r.rev := by
        simp [p₀, w', Equiv.Perm.mul_apply, transposition_eq_swap]
      have h2 : w' p₀.2 = strand r.rev := by
        simp [p₀, w', Equiv.Perm.mul_apply, transposition_eq_swap]
      rw [h1, h2, Fin.lt_def, val_strand, val_strandSucc]; exact Nat.lt_succ_self _
    have hS_eq : S'.erase p₀ = S := by
      ext ⟨a, b⟩
      rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, p₀, w', Equiv.Perm.mul_apply]
      constructor
      · rintro ⟨hne, hab, hlt'⟩
        refine ⟨hab, ?_⟩
        by_contra hnot_lt
        have hle : (w a).val < (w b).val :=
          lt_of_le_of_ne (not_lt.mp hnot_lt) (fun h ↦ hab.ne (w.injective (Fin.ext h)))
        rw [Fin.lt_def, val_transposition_apply, val_transposition_apply] at hlt'
        split_ifs at hlt' with h1 h2 h3 h4 h5 h6
        · omega
        · omega
        · omega
        · have ha : a = w⁻¹ (strand r.rev) := w.injective <| by
            change w a = w (w.symm (strand r.rev))
            rw [w.apply_symm_apply]; exact Fin.ext (by rw [h5, val_strand])
          have hb : b = w⁻¹ (strandSucc r.rev) := w.injective <| by
            change w b = w (w.symm (strandSucc r.rev))
            rw [w.apply_symm_apply]; exact Fin.ext (by rw [h4, val_strandSucc])
          exact hne (Prod.ext ha hb)
        all_goals omega
      · rintro ⟨hab, hlt_w⟩
        refine ⟨fun heq ↦ ?_, hab, ?_⟩
        · have ha : a = w⁻¹ (strand r.rev) := congrArg Prod.fst heq
          have hb : b = w⁻¹ (strandSucc r.rev) := congrArg Prod.snd heq
          have hwa : w a = strand r.rev := by rw [ha]; exact w.apply_symm_apply _
          have hwb : w b = strandSucc r.rev := by rw [hb]; exact w.apply_symm_apply _
          rw [hwa, hwb] at hlt_w
          exact absurd hlt_w <| not_lt.mpr <| by
            rw [Fin.le_def, val_strand, val_strandSucc]; exact Nat.le_succ _
        · rw [Fin.lt_def, val_transposition_apply, val_transposition_apply]
          have : (w b).val < (w a).val := hlt_w
          split_ifs with h1 h2 h3 h4 h5 h6
          · omega
          · have ha : a = w⁻¹ (strandSucc r.rev) := w.injective <| by
              change w a = w (w.symm (strandSucc r.rev))
              rw [w.apply_symm_apply]; exact Fin.ext (by rw [h3, val_strandSucc])
            have hb : b = w⁻¹ (strand r.rev) := w.injective <| by
              change w b = w (w.symm (strand r.rev))
              rw [w.apply_symm_apply]; exact Fin.ext (by rw [h1, val_strand])
            rw [ha, hb] at hab; exact absurd (hab.trans hpos_pair) (lt_irrefl _)
          all_goals omega
    rw [← Finset.mul_prod_erase S' _ hp₀S', hS_eq] at hstep
    have hfactor : rename (transposition r) (X (w' p₀.2).rev - X (w' p₀.1).rev :
        MvPolynomial (Fin n) R) = -(X (strandSucc r) - X (strand r)) := by
      have hw'1 : w' p₀.1 = strandSucc r.rev := by
        simp [p₀, w', Equiv.Perm.mul_apply, transposition_eq_swap]
      have hw'2 : w' p₀.2 = strand r.rev := by
        simp [p₀, w', Equiv.Perm.mul_apply, transposition_eq_swap]
      rw [hw'1, hw'2, strand_rev, strandSucc_rev, Fin.rev_rev, Fin.rev_rev, map_sub, rename_X,
        rename_X, transposition_eq_swap, Equiv.swap_apply_right, Equiv.swap_apply_left]
      ring
    have hrest : (∏ p ∈ S, rename (transposition r) (X (w' p.2).rev - X (w' p.1).rev :
        MvPolynomial (Fin n) R)) = ∏ p ∈ S, (X (w p.2).rev - X (w p.1).rev) :=
      Finset.prod_congr rfl fun p _ ↦ by
        simp only [w', Equiv.Perm.mul_apply, rev_transposition, Fin.rev_rev, map_sub, rename_X,
          transposition_apply_transposition]
    rw [hfactor, hrest] at hstep
    have hstep' : (X (strandSucc r) - X (strand r)) * equivSchubertClass R w w =
        (X (strandSucc r) - X (strand r)) * ∏ p ∈ S, (X (w p.2).rev - X (w p.1).rev) := by
      linear_combination -hstep
    exact isLeftRegular_X_sub_X (strand_ne_strandSucc r).symm hstep'

/-- At the identity permutation $1$, $[X_1]_T(v) = 1$ for every $v \in S_n$. -/
@[simp, grind =]
theorem equivSchubertClass_one (v : Equiv.Perm (Fin n)) :
    equivSchubertClass R 1 v = 1 := by
  have h1 : equivSchubertClass R (1 : Equiv.Perm (Fin n)) 1 = 1 := by
    rw [equivSchubertClass_self]
    have hempty : (Finset.univ.filter fun p : Fin n × Fin n ↦
        p.1 < p.2 ∧ (1 : Equiv.Perm (Fin n)) p.2 < (1 : Equiv.Perm (Fin n)) p.1) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun p _ ⟨h1, h2⟩ ↦ lt_asymm h1 h2
    rw [hempty, Finset.prod_empty]
  suffices ∀ d : ℕ, ∀ v : Equiv.Perm (Fin n),
      (permCoxeterSystem n).length v = d → equivSchubertClass R 1 v = 1 from
    this _ v rfl
  intro d
  induction d with
  | zero =>
    intro v hv
    have : v = 1 := (permCoxeterSystem n).length_eq_zero_iff.mp hv
    subst this; exact h1
  | succ d ih =>
    intro v hv
    have hv_ne : v ≠ 1 := fun h ↦ by subst h; simp at hv
    obtain ⟨r', hr'⟩ := (permCoxeterSystem n).exists_leftDescent_of_ne_one hv_ne
    have hdesc := (permCoxeterSystem n).isLeftDescent_iff.mp hr'
    rw [permCoxeterSystem_simple] at hdesc
    have hstep := equivSchubertClass_sub_rename_swap (R := R) 1 v r'.rev
    rw [Fin.rev_rev, ite_eq_right (by simp)] at hstep
    have hlen' : (permCoxeterSystem n).length (transposition r' * v) = d := by omega
    rw [ih (transposition r' * v) hlen', map_one, sub_eq_zero] at hstep
    exact hstep

/-- Over an integral domain `R`, the diagonal value $[X_w]_T(w)$ is nonzero. -/
theorem equivSchubertClass_self_ne_zero [IsDomain R] (w : Equiv.Perm (Fin n)) :
    equivSchubertClass R w w ≠ 0 := by
  rw [equivSchubertClass_self, Finset.prod_ne_zero_iff]
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  intro h0
  have hev := congrArg (eval (fun i : Fin n ↦ if i = (w p.2).rev then (1 : R) else 0)) h0
  have hne : (w p.1).rev ≠ (w p.2).rev := Fin.rev_injective.ne (ne_of_gt hp.2)
  simp [hne] at hev

/-- Over an integral domain `R`, the equivariant Schubert classes `{equivSchubertClass R w}` are
`MvPolynomial (Fin n) R`-linearly independent in `Equiv.Perm (Fin n) → MvPolynomial (Fin n) R`. -/
theorem equivSchubertClass_linearIndependent [IsDomain R] :
    LinearIndependent (MvPolynomial (Fin n) R) (equivSchubertClass R (n := n)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hnot; push Not at hnot
  obtain ⟨w₀, hw₀⟩ := hnot
  let S : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun w ↦ g w ≠ 0
  obtain ⟨w, hwS, hwmin⟩ := Finset.exists_min_image S (permCoxeterSystem n).length
    ⟨w₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw₀⟩⟩
  have hgw : g w ≠ 0 := (Finset.mem_filter.mp hwS).2
  have heval := congrFun hg w
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
  have hterm : ∀ u : Equiv.Perm (Fin n),
      g u * equivSchubertClass R u w = if u = w then g w * equivSchubertClass R w w else 0 := by
    intro u
    by_cases hgu : g u = 0
    · split_ifs with huw
      · exact absurd (huw ▸ hgu) hgw
      · rw [hgu, zero_mul]
    · split_ifs with huw
      · subst huw; rfl
      · have hle : (permCoxeterSystem n).length w ≤ (permCoxeterSystem n).length u :=
          hwmin u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgu⟩)
        have hnot_br : ¬ (permCoxeterSystem n).BruhatLE u w := fun hbr ↦
          huw (by
            by_contra hne
            have := hbr.length_lt_of_ne hne
            omega)
        rw [equivSchubertClass_eq_zero_of_not_bruhatLE hnot_br, mul_zero]
  rw [Finset.sum_congr rfl fun u _ ↦ hterm u, Finset.sum_ite_eq',
    ite_eq_left (Finset.mem_univ w)] at heval
  exact (mul_ne_zero hgw (equivSchubertClass_self_ne_zero w)) heval

/-- Helper: cancellation of a linear factor `X a - X b` preserves homogeneity. -/
private lemma isHomogeneous_of_X_sub_X_mul {d : ℕ} {a b : Fin n} (hab : a ≠ b)
    {f : MvPolynomial (Fin n) R} (hmul : ((X a - X b) * f).IsHomogeneous (d + 1)) :
    f.IsHomogeneous d := by
  intro m hm
  by_contra hdeg
  let k : ℕ := Finsupp.degree m
  have hwt_eq : ∀ μ : Fin n →₀ ℕ, Finsupp.weight 1 μ = Finsupp.degree μ := fun μ ↦ by
    rw [Finsupp.weight_apply, Finsupp.degree_apply]; simp [Finsupp.sum]
  have hne : homogeneousComponent k f ≠ 0 := by
    intro h0
    have := congrArg (fun p : MvPolynomial (Fin n) R ↦ p.coeff m) h0
    rw [coeff_homogeneousComponent, ite_eq_left rfl, AddMonoidAlgebra.coeff_zero] at this
    exact hm this
  have hlin : (X a - X b : MvPolynomial (Fin n) R).IsHomogeneous 1 :=
    (isHomogeneous_X R a).sub (isHomogeneous_X R b)
  have hcomp_mul : homogeneousComponent (k + 1) ((X a - X b) * f) =
      (X a - X b) * homogeneousComponent k f := by
    ext μ
    rw [coeff_homogeneousComponent]
    have hconv : ((X a - X b) * f) = ∑ i ∈ Finset.range (f.totalDegree + 1),
        (X a - X b) * homogeneousComponent i f := by
      rw [← Finset.mul_sum, sum_homogeneousComponent]
    by_cases hμ : Finsupp.degree μ = k + 1
    · rw [ite_eq_left hμ, hconv, MvPolynomial.coeff_sum]
      have hterm : ∀ i ∈ Finset.range (f.totalDegree + 1),
          ((X a - X b) * homogeneousComponent i f).coeff μ =
            if i = k then ((X a - X b) * homogeneousComponent k f).coeff μ else 0 := by
        intro i _
        split_ifs with hik
        · subst hik; rfl
        · have hhi : ((X a - X b) * homogeneousComponent i f).IsHomogeneous (1 + i) :=
            hlin.mul (homogeneousComponent_isHomogeneous i f)
          by_contra h0
          have hwt := hhi h0
          rw [hwt_eq] at hwt; omega
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      have hk_le : k ≤ f.totalDegree := le_totalDegree (mem_support_iff.mpr hm)
      exact ite_eq_left (Finset.mem_range.mpr (by omega))
    · rw [ite_eq_right hμ]
      have hhk : ((X a - X b) * homogeneousComponent k f).IsHomogeneous (1 + k) :=
        hlin.mul (homogeneousComponent_isHomogeneous k f)
      by_contra h0
      have hwt := hhk (Ne.symm h0)
      rw [hwt_eq] at hwt; omega
  have hzero : homogeneousComponent (k + 1) ((X a - X b) * f) = 0 := by
    ext μ; rw [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero]
    split_ifs with hμ
    · by_contra h0
      have hwt := hmul h0
      rw [hwt_eq] at hwt hdeg; omega
    · rfl
  rw [hcomp_mul] at hzero
  exact hne (isLeftRegular_X_sub_X hab (by
    change (X a - X b) * homogeneousComponent k f = (X a - X b) * 0
    rw [mul_zero]; exact hzero))

/-- Homogeneity of `[X_w]_T(v)` of degree `ℓ(w)` over any commutative ring `R`. -/
theorem equivSchubertClass_isHomogeneous (w v : Equiv.Perm (Fin n)) :
    (equivSchubertClass R w v).IsHomogeneous ((permCoxeterSystem n).length w) := by
  have hw0 := Equiv.Perm.isLongest_revPerm n
  suffices ∀ d : ℕ, ∀ w v : Equiv.Perm (Fin n),
      (permCoxeterSystem n).length (Fin.revPerm : Equiv.Perm (Fin n)) -
        (permCoxeterSystem n).length w = d →
      (equivSchubertClass R w v).IsHomogeneous ((permCoxeterSystem n).length w) from
    this _ w v rfl
  intro d
  induction d with
  | zero =>
    intro w v hd
    have hw : w = Fin.revPerm := eq_revPerm_of_length_eq (by have := hw0.length_le w; omega)
    subst hw
    rw [equivSchubertClass_revPerm]
    split_ifs
    · have hcard : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card =
          (permCoxeterSystem n).length (Fin.revPerm : Equiv.Perm (Fin n)) := by
        rw [Equiv.Perm.length_revPerm, Fintype.card_product_filter_lt, Fintype.card_fin]
      rw [← hcard, show (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card =
          ∑ _p ∈ Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2, 1 by simp]
      exact IsHomogeneous.prod _ _ (fun _ ↦ 1) fun p _ ↦
        (isHomogeneous_X R p.2).sub (isHomogeneous_X R p.1)
    · exact isHomogeneous_zero _ _ _
  | succ d ih =>
    intro w v hd
    obtain ⟨r, hlen_w', hd', hstep_all⟩ := exists_leftAscent_step (R := R) hd
    set w' := transposition r.rev * w
    have hstep := hstep_all v
    have hhom1 : (equivSchubertClass R w' v).IsHomogeneous ((permCoxeterSystem n).length w + 1) :=
      hlen_w' ▸ ih w' v hd'
    have hhom2 : (rename (transposition r)
        (equivSchubertClass R w' (transposition r.rev * v))).IsHomogeneous
        ((permCoxeterSystem n).length w + 1) :=
      (IsHomogeneous.rename_isHomogeneous_iff (transposition r).injective).mpr
        (hlen_w' ▸ ih w' (transposition r.rev * v) hd')
    exact isHomogeneous_of_X_sub_X_mul (strand_ne_strandSucc r).symm (hstep ▸ hhom1.sub hhom2)

/-- **GKM congruence** for fixed-point evaluations: for any polynomial `P` in
`MvPolynomial (Fin n) (MvPolynomial (Fin n) R)`, `v : Equiv.Perm (Fin n)`, and `a, b : Fin n`,
`t_{(v b).rev} - t_{(v a).rev}` divides `evalAtPerm R v P - evalAtPerm R (v * Equiv.swap a b) P`. -/
theorem evalAtPerm_sub_mul_swap_dvd (v : Equiv.Perm (Fin n)) (a b : Fin n)
    (P : MvPolynomial (Fin n) (MvPolynomial (Fin n) R)) :
    X (v b).rev - X (v a).rev ∣
      evalAtPerm R v P - evalAtPerm R (v * Equiv.swap a b) P := by
  have hren : evalAtPerm R (v * Equiv.swap a b) P =
      evalAtPerm R v (rename (Equiv.swap a b) P) := by
    induction P using MvPolynomial.induction_on with
    | C p => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp [map_mul, hp, rename_X, Equiv.Perm.mul_apply]
  rw [hren]
  obtain ⟨Q, hQ⟩ := X_sub_X_dvd_sub_rename_swap a b P
  refine ⟨evalAtPerm R v Q, ?_⟩
  have h := congrArg (evalAtPerm R v) hQ
  simp only [map_mul, map_sub, evalAtPerm_X] at h
  linear_combination h

end DoubleSchubert

end AlgebraicGeometry.EquivariantFlag

