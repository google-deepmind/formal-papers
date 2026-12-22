module

public import PaperLib.RingTheory.SegreSubalgebra.Defs
public import Mathlib.RingTheory.FiniteType

/-!
# Finite Generation, Augmentation Ideal, and Bihomogeneous Reynolds Retraction

For arbitrary index types `σ` and `τ` and a commutative semiring `R`, we establish the balanced
monomial characterization and Reynolds retraction properties of the Segre coordinate subalgebra
`MvPolynomial.segreSubalgebra R σ τ`, analyze its homogeneous augmentation ideal
`MvPolynomial.SegreSubalgebra.maxIdeal R σ τ` and residue algebra isomorphism, derive cyclically
pure ideal and radical contraction from `MvPolynomial (σ ⊕ τ) R`, and prove finite generation and
Noetherianity when `σ` and `τ` are finite.

## Main declarations

- `MvPolynomial.segreProj_monomial`, `MvPolynomial.segreProj_mul_of_eq`,
  `MvPolynomial.segreProj_mul_of_mem`, `MvPolynomial.mul_segreProj_of_mem`: action of `segreProj`
  on monomials and the left/right Reynolds identities.
- `MvPolynomial.exists_monomial_eq_mul_segreGen`,
  `MvPolynomial.monomial_mem_segreSubalgebra`: balanced monomial factorization and membership in
  `segreSubalgebra R σ τ`.
- `MvPolynomial.mem_segreSubalgebra_iff`, `MvPolynomial.mem_segreSubalgebra_iff_coeff`,
  `MvPolynomial.range_segreProj`: fixed-point, coefficient, and range characterizations of
  `segreSubalgebra R σ τ`, together with non-membership of single variables and nontriviality /
  properness witnesses over nontrivial base semirings (`MvPolynomial.X_inl_notMem_segreSubalgebra`,
  `MvPolynomial.X_inr_notMem_segreSubalgebra`, `MvPolynomial.segreGen_ne_zero`,
  `MvPolynomial.segreSubalgebra_ne_bot`, `MvPolynomial.segreSubalgebra_ne_top`,
  `MvPolynomial.segreSubalgebra_int_fin_one_ne_bot`,
  `MvPolynomial.segreSubalgebra_int_fin_one_ne_top`).
- `MvPolynomial.SegreSubalgebra.retraction`: surjective `R`-linear Reynolds retraction
  `MvPolynomial (σ ⊕ τ) R →ₗ[R] segreSubalgebra R σ τ`.
- `MvPolynomial.SegreSubalgebra.constantCoeffAlgHom`,
  `MvPolynomial.SegreSubalgebra.mem_maxIdeal_iff`,
  `MvPolynomial.SegreSubalgebra.ker_constantCoeffAlgHom`: constant-term evaluation on
  `segreSubalgebra R σ τ` and identification of its kernel with `maxIdeal R σ τ`.
- `MvPolynomial.SegreSubalgebra.quotientMaxIdealAlgEquiv`,
  `MvPolynomial.SegreSubalgebra.isPrime_maxIdeal`,
  `MvPolynomial.SegreSubalgebra.isMaximal_maxIdeal`: canonical residue `R`-algebra isomorphism
  `(segreSubalgebra R σ τ ⧸ maxIdeal R σ τ) ≃ₐ[R] R` and primality/maximality criteria.
- `MvPolynomial.SegreSubalgebra.comap_map_val_eq`,
  `MvPolynomial.SegreSubalgebra.mem_span_val_iff`,
  `MvPolynomial.SegreSubalgebra.mem_radical_span_val_iff`: cyclically pure ideal and radical
  contraction from `MvPolynomial (σ ⊕ τ) R` to `segreSubalgebra R σ τ`.
- `MvPolynomial.segreSubalgebra_fg`, `MvPolynomial.SegreSubalgebra.instFiniteType`,
  `MvPolynomial.SegreSubalgebra.instIsNoetherianRing`: finite generation and Noetherianity for
  finite `σ` and `τ`.
-/

@[expose] public section

namespace MvPolynomial

section CommSemiring

variable {R σ τ : Type*} [CommSemiring R]

/-- `segreProj` fixes `monomial d c` when `degLeft d = degRight d` and annihilates it otherwise. -/
@[simp, grind =]
theorem segreProj_monomial (d : σ ⊕ τ →₀ ℕ) (c : R) :
    segreProj (monomial d c) = if degLeft d = degRight d then monomial d c else 0 := by
  classical
  ext m
  rw [coeff_segreProj]
  by_cases hd : degLeft d = degRight d <;> by_cases hdm : m = d
  · subst hdm; simp [hd]
  · simp [hd, hdm]
  · subst hdm; simp [hd]
  · simp [hd, hdm]

/-- `segreProj` fixes every scalar constant `C c`. -/
@[simp, grind =]
theorem segreProj_C (c : R) : segreProj (C c : MvPolynomial (σ ⊕ τ) R) = C c := by
  rw [← monomial_zero', segreProj_monomial]
  simp

/-- `segreProj` fixes `1`. -/
@[simp, grind =]
theorem segreProj_one : segreProj (1 : MvPolynomial (σ ⊕ τ) R) = 1 := by
  simpa only [map_one] using segreProj_C (σ := σ) (τ := τ) (1 : R)

/-- `segreProj` annihilates every left coordinate variable `X (Sum.inl i)`. -/
@[simp, grind =]
theorem segreProj_X_inl (i : σ) : segreProj (X (Sum.inl i) : MvPolynomial (σ ⊕ τ) R) = 0 := by
  rw [X, segreProj_monomial, degLeft_single_inl, degRight_single_inl]
  simp

/-- `segreProj` annihilates every right coordinate variable `X (Sum.inr j)`. -/
@[simp, grind =]
theorem segreProj_X_inr (j : τ) : segreProj (X (Sum.inr j) : MvPolynomial (σ ⊕ τ) R) = 0 := by
  rw [X, segreProj_monomial, degLeft_single_inr, degRight_single_inr]
  simp

/-- `segreProj` fixes every Segre generator `segreGen i j`. -/
@[simp, grind =]
theorem segreProj_segreGen (i : σ) (j : τ) :
    segreProj (segreGen i j : MvPolynomial (σ ⊕ τ) R) = segreGen i j := by
  rw [segreGen_eq_monomial, segreProj_monomial, degLeft_segreExponent, degRight_segreExponent]
  simp

/-- Right Reynolds identity for `segreProj`: if `segreProj a = a`, then
`segreProj (p * a) = segreProj p * a` for every `p`. -/
theorem segreProj_mul_of_eq {a : MvPolynomial (σ ⊕ τ) R} (p : MvPolynomial (σ ⊕ τ) R)
    (ha : segreProj a = a) : segreProj (p * a) = segreProj p * a := by
  classical
  have ha_coeff : ∀ m : σ ⊕ τ →₀ ℕ, a.coeff m ≠ 0 → degLeft m = degRight m := by
    intro m hm
    by_contra hne
    apply hm
    have h := congr_arg (fun q ↦ q.coeff m) ha
    rw [coeff_segreProj] at h
    simp only [hne, ↓reduceIte] at h
    exact h.symm
  ext d
  rw [coeff_segreProj, coeff_mul, coeff_mul]
  by_cases hd : degLeft d = degRight d
  · simp only [hd, ↓reduceIte]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    by_cases hax : a.coeff x.2 = 0
    · simp [hax]
    · have hx2 : degLeft x.2 = degRight x.2 := ha_coeff x.2 hax
      have hsum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
      have hx1 : degLeft x.1 = degRight x.1 := by
        have hL : degLeft x.1 + degLeft x.2 = degLeft d := by rw [← map_add, hsum]
        have hR : degRight x.1 + degRight x.2 = degRight d := by rw [← map_add, hsum]
        omega
      rw [coeff_segreProj]
      simp only [hx1, ↓reduceIte]
  · simp only [hd, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    by_cases hax : a.coeff x.2 = 0
    · simp [hax]
    · have hx2 : degLeft x.2 = degRight x.2 := ha_coeff x.2 hax
      have hsum : x.1 + x.2 = d := Finset.mem_antidiagonal.mp hx
      have hx1 : degLeft x.1 ≠ degRight x.1 := by
        have hL : degLeft x.1 + degLeft x.2 = degLeft d := by rw [← map_add, hsum]
        have hR : degRight x.1 + degRight x.2 = degRight d := by rw [← map_add, hsum]
        omega
      rw [coeff_segreProj]
      simp only [hx1, ↓reduceIte, zero_mul]

/-- Every monomial `monomial d c` with positive left and right total degrees factors as
`monomial d' c * segreGen i j` for some `i : σ`, `j : τ`, and `d'` of left and right degrees one
smaller. -/
theorem exists_monomial_eq_mul_segreGen {d : σ ⊕ τ →₀ ℕ} (c : R)
    (hL : 0 < degLeft d) (hR : 0 < degRight d) :
    ∃ (i : σ) (j : τ) (d' : σ ⊕ τ →₀ ℕ),
      degLeft d' + 1 = degLeft d ∧
        degRight d' + 1 = degRight d ∧
        monomial d c = monomial d' c * segreGen i j := by
  classical
  have hexL : ∃ i : σ, d (Sum.inl i) ≠ 0 := by
    by_contra! h
    exact hL.ne' (degLeft_eq_zero_iff.mpr h)
  have hexR : ∃ j : τ, d (Sum.inr j) ≠ 0 := by
    by_contra! h
    exact hR.ne' (degRight_eq_zero_iff.mpr h)
  obtain ⟨i, hi⟩ := hexL
  obtain ⟨j, hj⟩ := hexR
  have hle : segreExponent (i, j) ≤ d := by
    intro v
    rw [segreExponent_def, add_apply]
    cases v with
    | inl i' =>
      by_cases hii' : i = i'
      · subst hii'
        simp [Nat.one_le_iff_ne_zero.mpr hi]
      · simp [hii']
    | inr j' =>
      by_cases hjj' : j = j'
      · subst hjj'
        simp [Nat.one_le_iff_ne_zero.mpr hj]
      · simp [hjj']
  have hd : d - segreExponent (i, j) + segreExponent (i, j) = d := tsub_add_cancel_of_le hle
  refine ⟨i, j, d - segreExponent (i, j), ?_, ?_, ?_⟩
  · calc
      degLeft (d - segreExponent (i, j)) + 1
        = degLeft (d - segreExponent (i, j) + segreExponent (i, j)) := by
          rw [map_add, degLeft_segreExponent]
      _ = degLeft d := congr_arg degLeft hd
  · calc
      degRight (d - segreExponent (i, j)) + 1
        = degRight (d - segreExponent (i, j) + segreExponent (i, j)) := by
          rw [map_add, degRight_segreExponent]
      _ = degRight d := congr_arg degRight hd
  · rw [segreGen_eq_monomial, monomial_mul_monomial, mul_one, hd]

/-- Every monomial `monomial d c` of balanced bidegree `(n, n)` belongs to
`segreSubalgebra R σ τ`. -/
theorem monomial_mem_segreSubalgebra_of_deg_eq (n : ℕ) (d : σ ⊕ τ →₀ ℕ) (c : R)
    (hL : degLeft d = n) (hR : degRight d = n) :
    monomial d c ∈ segreSubalgebra R σ τ := by
  induction n generalizing d with
  | zero =>
    have hd : d = 0 := eq_zero_iff_degLeft_eq_zero_and_degRight_eq_zero.mpr ⟨hL, hR⟩
    rw [hd, monomial_zero', ← algebraMap_eq]
    exact (segreSubalgebra R σ τ).algebraMap_mem c
  | succ m ih =>
    obtain ⟨i, j, d', hd'L, hd'R, hmon⟩ :=
      exists_monomial_eq_mul_segreGen (d := d) c (by omega) (by omega)
    rw [hmon]
    exact (segreSubalgebra R σ τ).mul_mem
      (ih d' (Nat.succ_inj.mp (hd'L.trans hL)) (Nat.succ_inj.mp (hd'R.trans hR)))
      (segreGen_mem_segreSubalgebra i j)

/-- Every balanced monomial (`degLeft d = degRight d`) belongs to `segreSubalgebra R σ τ`. -/
theorem monomial_mem_segreSubalgebra {d : σ ⊕ τ →₀ ℕ} (c : R) (hd : degLeft d = degRight d) :
    monomial d c ∈ segreSubalgebra R σ τ :=
  monomial_mem_segreSubalgebra_of_deg_eq (degRight d) d c hd rfl

/-- For every polynomial `p`, `segreProj p` belongs to `segreSubalgebra R σ τ`. -/
theorem segreProj_mem_segreSubalgebra (p : MvPolynomial (σ ⊕ τ) R) :
    segreProj p ∈ segreSubalgebra R σ τ := by
  rw [segreProj_def]
  refine (segreSubalgebra R σ τ).sum_mem fun d _ ↦ ?_
  split_ifs with hd
  · exact monomial_mem_segreSubalgebra (p.coeff d) hd
  · exact (segreSubalgebra R σ τ).zero_mem

/-- Every element of `segreSubalgebra R σ τ` is fixed by `segreProj`. -/
theorem segreProj_eq_self_of_mem {p : MvPolynomial (σ ⊕ τ) R}
    (hp : p ∈ segreSubalgebra R σ τ) : segreProj p = p := by
  rw [segreSubalgebra_def] at hp
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨⟨i, j⟩, rfl⟩
    exact segreProj_segreGen i j
  | algebraMap r =>
    rw [algebraMap_eq]
    exact segreProj_C r
  | add x y _ _ hx hy =>
    rw [map_add, hx, hy]
  | mul x y _ _ hx hy =>
    rw [segreProj_mul_of_eq x hy, hx]

/-- A polynomial belongs to `segreSubalgebra R σ τ` if and only if it is fixed by `segreProj`. -/
@[simp, grind =]
theorem mem_segreSubalgebra_iff {p : MvPolynomial (σ ⊕ τ) R} :
    p ∈ segreSubalgebra R σ τ ↔ segreProj p = p :=
  ⟨segreProj_eq_self_of_mem, fun hp ↦ hp ▸ segreProj_mem_segreSubalgebra p⟩

/-- Coefficient characterization of `segreSubalgebra R σ τ`: a polynomial `p` belongs to
`segreSubalgebra R σ τ` if and only if `p.coeff d = 0` for every unbalanced multi-index `d`
(`degLeft d ≠ degRight d`). -/
theorem mem_segreSubalgebra_iff_coeff {p : MvPolynomial (σ ⊕ τ) R} :
    p ∈ segreSubalgebra R σ τ ↔ ∀ d : σ ⊕ τ →₀ ℕ, degLeft d ≠ degRight d → p.coeff d = 0 := by
  rw [mem_segreSubalgebra_iff]
  constructor
  · intro hp d hd
    have hc := congr_arg (fun q ↦ q.coeff d) hp
    rw [coeff_segreProj] at hc
    simp only [hd, ↓reduceIte] at hc
    exact hc.symm
  · intro hp
    ext d
    rw [coeff_segreProj]
    by_cases hd : degLeft d = degRight d
    · simp only [hd, ↓reduceIte]
    · simp only [hd, ↓reduceIte, hp d hd]

/-- A nonzero monomial `monomial d c` (`c ≠ 0`) belongs to `segreSubalgebra R σ τ` if and only if
`degLeft d = degRight d`. -/
@[grind =]
theorem monomial_mem_segreSubalgebra_iff {d : σ ⊕ τ →₀ ℕ} {c : R} (hc : c ≠ 0) :
    monomial d c ∈ segreSubalgebra R σ τ ↔ degLeft d = degRight d := by
  classical
  refine ⟨fun hm ↦ ?_, monomial_mem_segreSubalgebra c⟩
  by_contra hne
  have h := mem_segreSubalgebra_iff_coeff.mp hm d hne
  simp only [coeff_monomial, ↓reduceIte] at h
  exact hc h

/-- Over a nontrivial commutative semiring, no left coordinate variable `X (Sum.inl i)` belongs to
`segreSubalgebra R σ τ`. -/
theorem X_inl_notMem_segreSubalgebra [Nontrivial R] (i : σ) :
    (X (Sum.inl i) : MvPolynomial (σ ⊕ τ) R) ∉ segreSubalgebra R σ τ := by
  classical
  rw [mem_segreSubalgebra_iff, segreProj_X_inl]
  intro h
  have hc := congr_arg (fun q : MvPolynomial (σ ⊕ τ) R ↦ q.coeff (Finsupp.single (Sum.inl i) 1)) h
  simp [X] at hc

/-- Over a nontrivial commutative semiring, no right coordinate variable `X (Sum.inr j)` belongs to
`segreSubalgebra R σ τ`. -/
theorem X_inr_notMem_segreSubalgebra [Nontrivial R] (j : τ) :
    (X (Sum.inr j) : MvPolynomial (σ ⊕ τ) R) ∉ segreSubalgebra R σ τ := by
  classical
  rw [mem_segreSubalgebra_iff, segreProj_X_inr]
  intro h
  have hc := congr_arg (fun q : MvPolynomial (σ ⊕ τ) R ↦ q.coeff (Finsupp.single (Sum.inr j) 1)) h
  simp [X] at hc

/-- Over a nontrivial commutative semiring, every Segre generator `segreGen i j` is nonzero. -/
theorem segreGen_ne_zero [Nontrivial R] (i : σ) (j : τ) :
    (segreGen i j : MvPolynomial (σ ⊕ τ) R) ≠ 0 := by
  rw [segreGen_eq_monomial]
  exact fun h ↦ one_ne_zero (monomial_eq_zero.mp h)

variable (R σ τ) in
/-- Over a nontrivial commutative semiring and nonempty index types, `segreSubalgebra R σ τ`
strictly contains the scalar subalgebra `⊥`. -/
theorem segreSubalgebra_ne_bot [Nontrivial R] [Nonempty σ] [Nonempty τ] :
    segreSubalgebra R σ τ ≠ ⊥ := by
  classical
  obtain ⟨i⟩ := ‹Nonempty σ›
  obtain ⟨j⟩ := ‹Nonempty τ›
  intro hbot
  have hmem : segreGen (R := R) i j ∈ (⊥ : Subalgebra R (MvPolynomial (σ ⊕ τ) R)) :=
    hbot ▸ segreGen_mem_segreSubalgebra i j
  rw [Algebra.mem_bot] at hmem
  obtain ⟨r, hr⟩ := hmem
  have hne : segreExponent (i, j) ≠ 0 := by
    intro h0
    have hdeg := congr_arg degLeft h0
    simp at hdeg
  have hc := congr_arg (fun q : MvPolynomial (σ ⊕ τ) R ↦ q.coeff (segreExponent (i, j))) hr
  simp only [algebraMap_eq, coeff_C, hne, ↓reduceIte, segreGen_eq_monomial,
    coeff_monomial] at hc
  exact one_ne_zero hc.symm

variable (R σ τ) in
/-- Over a nontrivial commutative semiring and a nonempty left index type, `segreSubalgebra R σ τ`
is a proper subalgebra of `MvPolynomial (σ ⊕ τ) R`. -/
theorem segreSubalgebra_ne_top [Nontrivial R] [Nonempty σ] :
    segreSubalgebra R σ τ ≠ ⊤ := by
  obtain ⟨i⟩ := ‹Nonempty σ›
  intro htop
  exact X_inl_notMem_segreSubalgebra (R := R) (τ := τ) i (htop.symm ▸ Algebra.mem_top)

/-- Concrete positive witness: over `ℤ`, `segreSubalgebra ℤ (Fin 1) (Fin 1)` strictly contains the
scalar subalgebra `⊥`. -/
theorem segreSubalgebra_int_fin_one_ne_bot : segreSubalgebra ℤ (Fin 1) (Fin 1) ≠ ⊥ :=
  segreSubalgebra_ne_bot ℤ (Fin 1) (Fin 1)

/-- Concrete negative witness: over `ℤ`, `segreSubalgebra ℤ (Fin 1) (Fin 1)` is a proper subalgebra
of `MvPolynomial (Fin 1 ⊕ Fin 1) ℤ`. -/
theorem segreSubalgebra_int_fin_one_ne_top : segreSubalgebra ℤ (Fin 1) (Fin 1) ≠ ⊤ :=
  segreSubalgebra_ne_top ℤ (Fin 1) (Fin 1)

/-- `segreProj` is idempotent. -/
@[simp, grind =]
theorem segreProj_idem (p : MvPolynomial (σ ⊕ τ) R) :
    segreProj (segreProj p) = segreProj p :=
  segreProj_eq_self_of_mem (segreProj_mem_segreSubalgebra p)

/-- The range of `segreProj` as an `R`-linear map equals `(segreSubalgebra R σ τ).toSubmodule`. -/
@[simp, grind =]
theorem range_segreProj :
    LinearMap.range (segreProj (R := R) (σ := σ) (τ := τ)) =
      (segreSubalgebra R σ τ).toSubmodule := by
  ext p
  simp only [LinearMap.mem_range, Subalgebra.mem_toSubmodule, mem_segreSubalgebra_iff]
  exact ⟨fun ⟨q, hq⟩ ↦ by rw [← hq, segreProj_idem], fun hp ↦ ⟨p, hp⟩⟩

/-- Right Reynolds identity for elements of `segreSubalgebra R σ τ`:
`segreProj (p * a) = segreProj p * a`. -/
theorem segreProj_mul_of_mem {a : MvPolynomial (σ ⊕ τ) R} (p : MvPolynomial (σ ⊕ τ) R)
    (ha : a ∈ segreSubalgebra R σ τ) : segreProj (p * a) = segreProj p * a :=
  segreProj_mul_of_eq p (segreProj_eq_self_of_mem ha)

/-- Left Reynolds identity for elements of `segreSubalgebra R σ τ`:
`segreProj (a * p) = a * segreProj p`. -/
theorem mul_segreProj_of_mem {a : MvPolynomial (σ ⊕ τ) R} (p : MvPolynomial (σ ⊕ τ) R)
    (ha : a ∈ segreSubalgebra R σ τ) : segreProj (a * p) = a * segreProj p := by
  rw [mul_comm, segreProj_mul_of_mem p ha, mul_comm]

/-- When `σ` and `τ` are finite, `segreSubalgebra R σ τ` is a finitely generated `R`-subalgebra. -/
theorem segreSubalgebra_fg [Finite σ] [Finite τ] : (segreSubalgebra R σ τ).FG := by
  rw [Subalgebra.fg_def]
  exact ⟨Set.range fun p : σ × τ ↦ segreGen p.1 p.2, Set.finite_range _, segreSubalgebra_def.symm⟩

namespace SegreSubalgebra

/-- `R`-linear Reynolds retraction `MvPolynomial (σ ⊕ τ) R →ₗ[R] segreSubalgebra R σ τ`
obtained by corestricting `segreProj` to `segreSubalgebra R σ τ`. -/
noncomputable def retraction : MvPolynomial (σ ⊕ τ) R →ₗ[R] segreSubalgebra R σ τ where
  toFun p := ⟨segreProj p, segreProj_mem_segreSubalgebra p⟩
  map_add' p q := Subtype.ext (map_add segreProj p q)
  map_smul' r p := Subtype.ext (map_smul segreProj r p)

/-- Unfolding equation for `SegreSubalgebra.retraction`. -/
theorem retraction_def (p : MvPolynomial (σ ⊕ τ) R) :
    retraction p = ⟨segreProj p, segreProj_mem_segreSubalgebra p⟩ :=
  rfl

/-- Coercion of `retraction p` to `MvPolynomial (σ ⊕ τ) R` recovers `segreProj p`. -/
@[simp, grind =]
theorem coe_retraction_apply (p : MvPolynomial (σ ⊕ τ) R) :
    (retraction p : MvPolynomial (σ ⊕ τ) R) = segreProj p :=
  rfl

/-- `retraction` is a left inverse to the canonical inclusion of `segreSubalgebra R σ τ`. -/
@[simp, grind =]
theorem retraction_coe (a : segreSubalgebra R σ τ) : retraction a.val = a :=
  Subtype.ext (segreProj_eq_self_of_mem a.property)

/-- `retraction` is surjective onto `segreSubalgebra R σ τ`. -/
theorem retraction_surjective :
    Function.Surjective (retraction (R := R) (σ := σ) (τ := τ)) :=
  fun a ↦ ⟨a.val, retraction_coe a⟩

/-- Right `segreSubalgebra`-linearity (Reynolds identity) of `retraction`. -/
@[simp, grind =]
theorem retraction_mul_val (p : MvPolynomial (σ ⊕ τ) R) (a : segreSubalgebra R σ τ) :
    retraction (p * a.val) = retraction p * a :=
  Subtype.ext (segreProj_mul_of_mem p a.property)

/-- Left `segreSubalgebra`-linearity (Reynolds identity) of `retraction`. -/
@[simp, grind =]
theorem val_mul_retraction (a : segreSubalgebra R σ τ) (p : MvPolynomial (σ ⊕ τ) R) :
    retraction (a.val * p) = a * retraction p :=
  Subtype.ext (mul_segreProj_of_mem p a.property)

/-- Constant-term evaluation restricted to `segreSubalgebra R σ τ` as an `R`-algebra
homomorphism. -/
noncomputable def constantCoeffAlgHom : segreSubalgebra R σ τ →ₐ[R] R where
  toRingHom := constantCoeff.comp (segreSubalgebra R σ τ).val.toRingHom
  commutes' r := by simp [algebraMap_eq]

/-- Unfolding equation for the underlying ring homomorphism of `constantCoeffAlgHom`. -/
theorem constantCoeffAlgHom_def :
    (constantCoeffAlgHom (R := R) (σ := σ) (τ := τ)).toRingHom =
      constantCoeff.comp (segreSubalgebra R σ τ).val.toRingHom :=
  rfl

/-- `constantCoeffAlgHom` evaluates `a` to `constantCoeff a.1`. -/
@[simp, grind =]
theorem constantCoeffAlgHom_apply (a : segreSubalgebra R σ τ) :
    constantCoeffAlgHom a = constantCoeff a.val :=
  rfl

/-- `constantCoeffAlgHom` is surjective onto `R`. -/
theorem constantCoeffAlgHom_surjective :
    Function.Surjective (constantCoeffAlgHom (R := R) (σ := σ) (τ := τ)) :=
  fun r ↦ ⟨algebraMap R (segreSubalgebra R σ τ) r, AlgHom.commutes _ r⟩

/-- An element `a : segreSubalgebra R σ τ` belongs to the homogeneous augmentation ideal
`maxIdeal R σ τ` if and only if `constantCoeff a.1 = 0`. -/
@[simp, grind =]
theorem mem_maxIdeal_iff {a : segreSubalgebra R σ τ} :
    a ∈ maxIdeal R σ τ ↔ constantCoeff a.val = 0 := by
  constructor
  · intro ha
    have hle : maxIdeal R σ τ ≤
        RingHom.ker (constantCoeffAlgHom (R := R) (σ := σ) (τ := τ)).toRingHom := by
      rw [maxIdeal_def, Ideal.span_le]
      rintro x ⟨⟨i, j⟩, rfl⟩
      simp [SetLike.mem_coe, RingHom.mem_ker]
    exact RingHom.mem_ker.mp (hle ha)
  · intro ha0
    classical
    have hmem : ∀ d ∈ a.val.support,
        monomial d (a.val.coeff d) ∈ segreSubalgebra R σ τ := by
      intro d hd
      refine monomial_mem_segreSubalgebra (a.val.coeff d) ?_
      by_contra hne
      exact mem_support_iff.mp hd (mem_segreSubalgebra_iff_coeff.mp a.property d hne)
    have hasum : a = ∑ d ∈ a.val.support.attach,
        (⟨monomial d.val (a.val.coeff d.val), hmem d.val d.property⟩ : segreSubalgebra R σ τ) := by
      apply Subtype.ext
      symm
      exact ((map_sum (segreSubalgebra R σ τ).val
        (fun d : {x // x ∈ a.val.support} ↦
          (⟨monomial d.val (a.val.coeff d.val), hmem d.val d.property⟩ : segreSubalgebra R σ τ))
        a.val.support.attach).trans
        (Finset.sum_attach a.val.support (fun d ↦ monomial d (a.val.coeff d)))).trans
        (support_sum_monomial_coeff a.val)
    rw [hasum]
    refine (maxIdeal R σ τ).sum_mem fun d _ ↦ ?_
    have hd_coeff : a.val.coeff d.val ≠ 0 := mem_support_iff.mp d.property
    have hd_ne_zero : d.val ≠ 0 := by
      intro hd0
      apply hd_coeff
      rw [hd0, ← constantCoeff_eq, ha0]
    have hdeg : degLeft d.val = degRight d.val := by
      by_contra hne
      exact hd_coeff (mem_segreSubalgebra_iff_coeff.mp a.property d.val hne)
    have hposL : 0 < degLeft d.val := by
      refine Nat.pos_of_ne_zero fun hL0 ↦ hd_ne_zero ?_
      exact eq_zero_iff_degLeft_eq_zero_and_degRight_eq_zero.mpr ⟨hL0, hdeg.symm.trans hL0⟩
    have hposR : 0 < degRight d.val := hdeg ▸ hposL
    obtain ⟨i, j, d', hd'L, hd'R, hfac⟩ :=
      exists_monomial_eq_mul_segreGen (a.val.coeff d.val) hposL hposR
    have hd'deg : degLeft d' = degRight d' := by omega
    have hd'mem : monomial d' (a.val.coeff d.val) ∈ segreSubalgebra R σ τ :=
      monomial_mem_segreSubalgebra (a.val.coeff d.val) hd'deg
    have hmul : (⟨monomial d.val
        (a.val.coeff d.val), hmem d.val d.property⟩ : segreSubalgebra R σ τ) =
        ⟨monomial d' (a.val.coeff d.val), hd'mem⟩ * gen i j :=
      Subtype.ext hfac
    rw [hmul]
    exact (maxIdeal R σ τ).mul_mem_left _ (gen_mem_maxIdeal i j)

/-- Over a nontrivial commutative semiring, `1` does not belong to `maxIdeal R σ τ`. -/
theorem one_notMem_maxIdeal [Nontrivial R] : (1 : segreSubalgebra R σ τ) ∉ maxIdeal R σ τ := by
  simp

/-- The ring-theoretic kernel of `constantCoeffAlgHom` equals `maxIdeal R σ τ`. -/
theorem ker_constantCoeffAlgHom :
    RingHom.ker (constantCoeffAlgHom (R := R) (σ := σ) (τ := τ)).toRingHom =
      maxIdeal R σ τ := by
  ext a
  simp [RingHom.mem_ker]

/-- Cyclically pure ideal contraction: extending an ideal `I` of `segreSubalgebra R σ τ` to
`MvPolynomial (σ ⊕ τ) R` and contracting back recovers `I`. -/
@[grind =]
theorem comap_map_val_eq (I : Ideal (segreSubalgebra R σ τ)) :
    (I.map (segreSubalgebra R σ τ).val.toRingHom).comap
      (segreSubalgebra R σ τ).val.toRingHom = I := by
  refine le_antisymm (fun a ha ↦ ?_) Ideal.le_comap_map
  have hspan : ∀ q : MvPolynomial (σ ⊕ τ) R, retraction (q * a.val) ∈ I := by
    refine Submodule.span_induction
      (p := fun x _ ↦ ∀ q : MvPolynomial (σ ⊕ τ) R, retraction (q * x) ∈ I) ?_ ?_ ?_ ?_ ha
    · rintro _ ⟨x, hx, rfl⟩ q
      change retraction (q * x.val) ∈ I
      rw [retraction_mul_val]
      exact I.mul_mem_left _ hx
    · intro q
      rw [mul_zero, map_zero]
      exact I.zero_mem
    · intro x y _ _ hx hy q
      rw [mul_add, map_add]
      exact I.add_mem (hx q) (hy q)
    · intro c x _ hx q
      rw [smul_eq_mul, ← mul_assoc]
      exact hx (q * c)
  simpa only [one_mul, retraction_coe] using hspan 1

/-- Cyclically pure ideal contraction for the coerced ring homomorphism of
`(segreSubalgebra R σ τ).val`. -/
@[simp, grind =]
theorem comap_map_coe_val_eq (I : Ideal (segreSubalgebra R σ τ)) :
    (I.map ((segreSubalgebra R σ τ).val :
        segreSubalgebra R σ τ →+* MvPolynomial (σ ⊕ τ) R)).comap
      ((segreSubalgebra R σ τ).val :
        segreSubalgebra R σ τ →+* MvPolynomial (σ ⊕ τ) R) = I :=
  comap_map_val_eq I

/-- An element `a : segreSubalgebra R σ τ` whose image lies in the ambient ideal spanned by
`Subtype.val '' s` already belongs to `Ideal.span s` inside `segreSubalgebra R σ τ`. -/
theorem mem_span_of_mem_span_val {s : Set (segreSubalgebra R σ τ)}
    {a : segreSubalgebra R σ τ} (ha : a.val ∈ Ideal.span (Subtype.val '' s)) :
    a ∈ Ideal.span s := by
  have hmap : Ideal.span (Subtype.val '' s) =
      (Ideal.span s).map (segreSubalgebra R σ τ).val.toRingHom :=
    (Ideal.map_span (segreSubalgebra R σ τ).val.toRingHom s).symm
  rw [← comap_map_val_eq (Ideal.span s), Ideal.mem_comap, ← hmap]
  exact ha

/-- Ideal span contraction equivalence for subsets of `segreSubalgebra R σ τ`. -/
@[simp, grind =]
theorem mem_span_val_iff {s : Set (segreSubalgebra R σ τ)} {a : segreSubalgebra R σ τ} :
    a.val ∈ Ideal.span (Subtype.val '' s) ↔ a ∈ Ideal.span s := by
  refine ⟨mem_span_of_mem_span_val, fun ha ↦ ?_⟩
  have hmap : Ideal.span (Subtype.val '' s) =
      (Ideal.span s).map (segreSubalgebra R σ τ).val.toRingHom :=
    (Ideal.map_span (segreSubalgebra R σ τ).val.toRingHom s).symm
  rw [hmap]
  exact Ideal.mem_map_of_mem (segreSubalgebra R σ τ).val.toRingHom ha

/-- Radical span contraction for subsets of `segreSubalgebra R σ τ`: if `a.1` lies in the
radical of `Ideal.span (Subtype.val '' s)`, then `a` lies in `(Ideal.span s).radical`. -/
theorem mem_radical_span_of_mem_radical_span_val {s : Set (segreSubalgebra R σ τ)}
    {a : segreSubalgebra R σ τ} (ha : a.val ∈ (Ideal.span (Subtype.val '' s)).radical) :
    a ∈ (Ideal.span s).radical := by
  obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp ha
  exact Ideal.mem_radical_iff.mpr ⟨n, mem_span_of_mem_span_val (by simpa using hn)⟩

/-- Radical span contraction equivalence for subsets of `segreSubalgebra R σ τ`. -/
@[simp, grind =]
theorem mem_radical_span_val_iff {s : Set (segreSubalgebra R σ τ)}
    {a : segreSubalgebra R σ τ} :
    a.val ∈ (Ideal.span (Subtype.val '' s)).radical ↔ a ∈ (Ideal.span s).radical := by
  refine ⟨mem_radical_span_of_mem_radical_span_val, fun ⟨n, hn⟩ ↦ ?_⟩
  exact ⟨n, by simpa using mem_span_val_iff.mpr hn⟩

/-- Ideal span contraction equivalence for indexed families in `segreSubalgebra R σ τ`. -/
@[simp]
theorem mem_span_range_val_iff {ι : Sort*} {f : ι → segreSubalgebra R σ τ}
    {a : segreSubalgebra R σ τ} :
    a.val ∈ Ideal.span (Set.range fun i ↦ (f i).val) ↔ a ∈ Ideal.span (Set.range f) := by
  rw [show (Set.range fun i ↦ (f i).val) = Subtype.val '' Set.range f from
    Set.range_comp Subtype.val f, mem_span_val_iff]

/-- Radical span contraction equivalence for indexed families in `segreSubalgebra R σ τ`. -/
@[simp]
theorem mem_radical_span_range_val_iff {ι : Sort*} {f : ι → segreSubalgebra R σ τ}
    {a : segreSubalgebra R σ τ} :
    a.val ∈ (Ideal.span (Set.range fun i ↦ (f i).val)).radical ↔
      a ∈ (Ideal.span (Set.range f)).radical := by
  rw [show (Set.range fun i ↦ (f i).val) = Subtype.val '' Set.range f from
    Set.range_comp Subtype.val f, mem_radical_span_val_iff]

/-- When `σ` and `τ` are finite, `segreSubalgebra R σ τ` is an `R`-algebra of finite type. -/
instance instFiniteType [Finite σ] [Finite τ] :
    Algebra.FiniteType R (segreSubalgebra R σ τ) :=
  (segreSubalgebra R σ τ).fg_iff_finiteType.mp segreSubalgebra_fg

end SegreSubalgebra

end CommSemiring

namespace SegreSubalgebra

section CommRing

variable {R σ τ : Type*} [CommRing R]

variable (R σ τ) in
/-- Canonical `R`-algebra isomorphism `(segreSubalgebra R σ τ ⧸ maxIdeal R σ τ) ≃ₐ[R] R`
induced by constant-term evaluation. -/
noncomputable def quotientMaxIdealAlgEquiv :
    (segreSubalgebra R σ τ ⧸ maxIdeal R σ τ) ≃ₐ[R] R :=
  (Ideal.quotientEquivAlgOfEq R ker_constantCoeffAlgHom.symm).trans
    (Ideal.quotientKerAlgEquivOfRightInverse
      (f := constantCoeffAlgHom (R := R) (σ := σ) (τ := τ))
      (g := algebraMap R (segreSubalgebra R σ τ))
      (AlgHom.commutes _))

/-- Unfolding equation for `quotientMaxIdealAlgEquiv`. -/
theorem quotientMaxIdealAlgEquiv_def :
    quotientMaxIdealAlgEquiv R σ τ =
      (Ideal.quotientEquivAlgOfEq R ker_constantCoeffAlgHom.symm).trans
        (Ideal.quotientKerAlgEquivOfRightInverse
          (f := constantCoeffAlgHom (R := R) (σ := σ) (τ := τ))
          (g := algebraMap R (segreSubalgebra R σ τ))
          (AlgHom.commutes _)) :=
  rfl

/-- `quotientMaxIdealAlgEquiv` sends the residue class of `a` to `constantCoeff a.1`. -/
@[simp, grind =]
theorem quotientMaxIdealAlgEquiv_mk (a : segreSubalgebra R σ τ) :
    quotientMaxIdealAlgEquiv R σ τ (Ideal.Quotient.mk (maxIdeal R σ τ) a) =
      constantCoeff a.val :=
  rfl

/-- The inverse of `quotientMaxIdealAlgEquiv` sends `r : R` to the residue class of
`algebraMap R (segreSubalgebra R σ τ) r`. -/
@[simp, grind =]
theorem quotientMaxIdealAlgEquiv_symm_apply (r : R) :
    (quotientMaxIdealAlgEquiv R σ τ).symm r =
      Ideal.Quotient.mk (maxIdeal R σ τ) (algebraMap R (segreSubalgebra R σ τ) r) := by
  apply (quotientMaxIdealAlgEquiv R σ τ).injective
  simp

/-- Over an integral domain `R`, the homogeneous augmentation ideal `maxIdeal R σ τ` is a prime
ideal of `segreSubalgebra R σ τ`. -/
theorem isPrime_maxIdeal [IsDomain R] : (maxIdeal R σ τ).IsPrime := by
  rw [← ker_constantCoeffAlgHom]
  exact RingHom.ker_isPrime _

/-- Over a Noetherian commutative ring `R` and finite index types `σ` and `τ`,
`segreSubalgebra R σ τ` is a Noetherian ring. -/
instance instIsNoetherianRing [IsNoetherianRing R] [Finite σ] [Finite τ] :
    IsNoetherianRing (segreSubalgebra R σ τ) :=
  Algebra.FiniteType.isNoetherianRing R (segreSubalgebra R σ τ)

end CommRing

section Field

variable {K σ τ : Type*} [Field K]

/-- Over a field `K`, the homogeneous augmentation ideal `maxIdeal K σ τ` is a maximal ideal of
`segreSubalgebra K σ τ`. -/
theorem isMaximal_maxIdeal : (maxIdeal K σ τ).IsMaximal := by
  rw [← ker_constantCoeffAlgHom]
  exact RingHom.ker_isMaximal_of_surjective _ constantCoeffAlgHom_surjective

end Field

end SegreSubalgebra

end MvPolynomial
