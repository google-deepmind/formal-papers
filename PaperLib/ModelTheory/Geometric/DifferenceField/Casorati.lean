module

public import PaperLib.ModelTheory.Geometric.DifferenceField.InversiveHull

/-!
# Casorati Determinants, Linear Difference Equations, and Polynomial Witnesses

This module develops Casorati matrix and determinant calculus, the ring-level and field-level
Casorati linear independence criteria, solution spaces of monic linear difference equations, and
nontrivial polynomial difference-ring witnesses:

- Casorati matrices (`RingHom.casoratiMatrix`) and Casorati determinants (`RingHom.casorati`),
  scalar change-of-basis transformation (`RingHom.casorati_sum_smul`), and ring-level linear
  independence criteria (`RingHom.linearIndependent_of_casorati_mem_nonZeroDivisors`,
  `RingHom.linearIndependent_of_casorati_ne_zero`).
- The field-level Casorati criterion (`RingHom.casorati_ne_zero_iff`,
  `RingHom.casorati_ne_zero_iff_eqLocusField`), linear difference operator solution spaces
  (`RingHom.linearDiffKer`), finite-dimensionality (`RingHom.instFiniteLinearDiffKer`), rank upper
  bound (`RingHom.rank_linearDiffKer_le`), and full-rank Casorati characterization
  (`RingHom.rank_linearDiffKer_eq_iff`).
- Nontrivial separation witnesses on $\mathbb{Q}[X]$ (`RingHom.polyRatSqEndo`,
  `RingHom.polyRatShiftEndo`) separating inversive from non-inversive endomorphisms and nonzero
  from vanishing Casorati determinants.

## Main declarations

- `RingHom.casoratiMatrix`, `RingHom.casorati`, `RingHom.casorati_sum_smul`,
  `RingHom.linearIndependent_of_casorati_mem_nonZeroDivisors`,
  `RingHom.casorati_ne_zero_iff`: Casorati determinant calculus and linear independence criteria.
- `RingHom.linearDiffKer`, `RingHom.instFiniteLinearDiffKer`, `RingHom.rank_linearDiffKer_le`,
  `RingHom.rank_linearDiffKer_eq_iff`: linear difference equations over difference fields.
- `RingHom.polyRatSqEndo`, `RingHom.polyRatShiftEndo`: explicit polynomial witnesses.

## References

* Rui-Chun Chen, Zhi-Tao Wen, *Difference "abc" theorem for entire functions and Difference
  analogue of truncated version of Nevanlinna second main theorem*, arXiv:2405.06317 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace RingHom

open Matrix

section CasoratiSemiring

variable {R : Type*} [Semiring R]

/-- The Casorati matrix of a finite family $f : \mathrm{Fin}\, n \to R$ with respect to a
semiring endomorphism $\sigma : R \to R$, whose $(i, j)$ entry is $\sigma^i(f_j)$. -/
def casoratiMatrix (σ : R →+* R) {n : ℕ} (f : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ (σ^[i.val]) (f j)

/-- Definitional equality for `RingHom.casoratiMatrix`. -/
theorem casoratiMatrix_def (σ : R →+* R) {n : ℕ} (f : Fin n → R) :
    σ.casoratiMatrix f = Matrix.of fun i j ↦ (σ^[i.val]) (f j) :=
  rfl

/-- Entrywise evaluation of `RingHom.casoratiMatrix`: the $(i, j)$ entry is $\sigma^i(f_j)$. -/
@[simp, grind =]
theorem casoratiMatrix_apply (σ : R →+* R) {n : ℕ} (f : Fin n → R) (i j : Fin n) :
    σ.casoratiMatrix f i j = (σ^[i.val]) (f j) :=
  rfl

end CasoratiSemiring

section CasoratiCommRing

variable {R : Type*} [CommRing R]

/-- The Casorati determinant of a finite family $f : \mathrm{Fin}\, n \to R$ with respect to a
ring endomorphism $\sigma : R \to R$, defined as the determinant of `σ.casoratiMatrix f`. -/
def casorati (σ : R →+* R) {n : ℕ} (f : Fin n → R) : R :=
  (σ.casoratiMatrix f).det

/-- Definitional equality for `RingHom.casorati`. -/
theorem casorati_def (σ : R →+* R) {n : ℕ} (f : Fin n → R) :
    σ.casorati f = (σ.casoratiMatrix f).det :=
  rfl

/-- The Casorati determinant of the empty tuple is $1$. -/
@[simp]
theorem casorati_empty (σ : R →+* R) (f : Fin 0 → R) : σ.casorati f = 1 :=
  Matrix.det_fin_zero

/-- The Casorati determinant of a singleton tuple is its unique entry. -/
@[simp]
theorem casorati_singleton (σ : R →+* R) (f : Fin 1 → R) : σ.casorati f = f 0 := by
  rw [casorati_def, Matrix.det_fin_one, casoratiMatrix_apply]
  rfl

/-- Explicit formula for the $2 \times 2$ Casorati determinant:
$\mathrm{casorati}_\sigma(f_0, f_1) = f_0 \sigma(f_1) - \sigma(f_0) f_1$. -/
theorem casorati_pair (σ : R →+* R) (f : Fin 2 → R) :
    σ.casorati f = f 0 * σ (f 1) - σ (f 0) * f 1 := by
  rw [casorati_def, Matrix.det_fin_two]
  simp only [casoratiMatrix_apply, Fin.val_zero, Fin.val_one, Function.iterate_zero_apply,
    Function.iterate_one]
  rw [mul_comm (f 1) (σ (f 0))]

end CasoratiCommRing

section CasoratiChangeOfBasis

private lemma iterate_sum_smul_of_fix {k R : Type*} [CommSemiring k] [Semiring R] [Algebra k R]
    (σ : R →+* R) (hfix : ∀ c : k, σ (algebraMap k R c) = algebraMap k R c)
    {ι : Type*} (s : Finset ι) (c : ι → k) (f : ι → R) (m : ℕ) :
    (σ^[m]) (∑ i ∈ s, c i • f i) = ∑ i ∈ s, c i • (σ^[m]) (f i) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Algebra.smul_def, map_mul, hfix, ← Function.iterate_succ_apply' (f := σ),
      ← Algebra.smul_def]

section CommRingScalars

variable {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]

/-- Under a scalar matrix change of family $g_j = \sum_i A_{i j} \cdot f_i$ with coefficients fixed
by $\sigma$, the Casorati matrix multiplies on the right by the mapped coefficient matrix. -/
theorem casoratiMatrix_sum_smul (σ : R →+* R)
    (hfix : ∀ c : k, σ (algebraMap k R c) = algebraMap k R c)
    {n : ℕ} (f : Fin n → R) (A : Matrix (Fin n) (Fin n) k) :
    σ.casoratiMatrix (fun j ↦ ∑ i, A i j • f i) =
      σ.casoratiMatrix f * (algebraMap k R).mapMatrix A := by
  ext i j
  rw [casoratiMatrix_apply, iterate_sum_smul_of_fix σ hfix]
  simp [Matrix.mul_apply, Algebra.smul_def, mul_comm]

/-- Scalar change of basis for the Casorati determinant: if $\sigma$ fixes every scalar from $k$,
then replacing $f$ by $g_j = \sum_i A_{i j} \cdot f_i$ multiplies `σ.casorati f` by the mapped
determinant of $A$. -/
theorem casorati_sum_smul (σ : R →+* R)
    (hfix : ∀ c : k, σ (algebraMap k R c) = algebraMap k R c)
    {n : ℕ} (f : Fin n → R) (A : Matrix (Fin n) (Fin n) k) :
    σ.casorati (fun j ↦ ∑ i, A i j • f i) = σ.casorati f * algebraMap k R A.det := by
  rw [casorati_def, σ.casoratiMatrix_sum_smul hfix, Matrix.det_mul, ← RingHom.map_det,
    ← casorati_def]

/-- An invertible scalar change of basis over a $\sigma$-fixed base ring $k$ preserves nonvanishing
of the Casorati determinant. -/
theorem casorati_sum_smul_ne_zero_iff (σ : R →+* R)
    (hfix : ∀ c : k, σ (algebraMap k R c) = algebraMap k R c)
    {n : ℕ} (f : Fin n → R) (A : Matrix (Fin n) (Fin n) k) (hA : IsUnit A.det) :
    σ.casorati (fun j ↦ ∑ i, A i j • f i) ≠ 0 ↔ σ.casorati f ≠ 0 := by
  rw [σ.casorati_sum_smul hfix]
  simpa using ((hA.map (algebraMap k R)).mul_left_inj (b := σ.casorati f) (c := 0)).not

end CommRingScalars

section SemiringScalars

variable {k R : Type*} [CommSemiring k] [CommRing R] [Algebra k R] [FaithfulSMul k R]

/-- If `σ.casorati f` is a non-zero-divisor in $R$ and $\sigma$ fixes every scalar from a
faithfully acting commutative semiring $k$, then $f$ is linearly independent over $k$. -/
theorem linearIndependent_of_casorati_mem_nonZeroDivisors (σ : R →+* R)
    (hfix : ∀ c : k, σ (algebraMap k R c) = algebraMap k R c)
    {n : ℕ} {f : Fin n → R} (hc : σ.casorati f ∈ nonZeroDivisors R) :
    LinearIndependent k f := by
  classical
  rw [casorati_def] at hc
  apply Fintype.linearIndependent_iffₛ.mpr
  intro a b hab j
  apply FaithfulSMul.algebraMap_injective k R
  have hjets :
      σ.casoratiMatrix f *ᵥ (fun l ↦ algebraMap k R (a l)) =
        σ.casoratiMatrix f *ᵥ (fun l ↦ algebraMap k R (b l)) := by
    ext i
    have h := congrArg (σ^[i.val]) hab
    rw [iterate_sum_smul_of_fix σ hfix, iterate_sum_smul_of_fix σ hfix] at h
    simpa [Matrix.mulVec, dotProduct, Algebra.smul_def, mul_comm] using h
  exact congrFun (Matrix.mulVec_injective_of_det_mem_nonZeroDivisors hc hjets) j

/-- Over a commutative ring without zero divisors, nonvanishing of the Casorati determinant implies
linear independence over any faithfully acting $\sigma$-fixed scalar semiring $k$. -/
theorem linearIndependent_of_casorati_ne_zero [NoZeroDivisors R] (σ : R →+* R)
    (hfix : ∀ c : k, σ (algebraMap k R c) = algebraMap k R c)
    {n : ℕ} {f : Fin n → R} (hc : σ.casorati f ≠ 0) :
    LinearIndependent k f :=
  σ.linearIndependent_of_casorati_mem_nonZeroDivisors hfix (mem_nonZeroDivisors_of_ne_zero hc)

end SemiringScalars

end CasoratiChangeOfBasis

section CasoratiFieldCriterion

private theorem exists_smul_eq_zero_of_casorati_eq_zero {F₀ K : Type*} [CommSemiring F₀]
    [Field K] [Algebra F₀ K] (σ : K →+* K)
    (hconst : ∀ x : K, σ x = x → ∃ c : F₀, algebraMap F₀ K c = x) {n : ℕ}
    {f : Fin (n + 1) → K}
    (hN : (σ.casoratiMatrix (fun j : Fin n ↦ f j.castSucc)).det ≠ 0)
    (hdet : (σ.casoratiMatrix f).det = 0) :
    ∃ a : Fin (n + 1) → F₀, ∑ j, a j • f j = 0 ∧ algebraMap F₀ K (a (Fin.last n)) = 1 := by
  classical
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) K := σ.casoratiMatrix f
  let N : Matrix (Fin n) (Fin n) K := σ.casoratiMatrix (fun j : Fin n ↦ f j.castSucc)
  obtain ⟨c, hc, hMc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hrow (i : Fin (n + 1)) : ∑ j, M i j * c j = 0 := congrFun hMc i
  have hlast : c (Fin.last n) ≠ 0 := by
    intro hz
    have hNc : N *ᵥ (fun j ↦ c j.castSucc) = 0 := by
      ext i
      have h := hrow i.castSucc
      simpa [Fin.sum_univ_castSucc, hz, M, N, Matrix.mulVec, dotProduct] using h
    have hzero := Matrix.eq_zero_of_mulVec_eq_zero hN hNc
    apply hc
    ext j
    refine Fin.lastCases hz (fun i ↦ congrFun hzero i) j
  let b : Fin (n + 1) → K := fun j ↦ c j / c (Fin.last n)
  have hb : b (Fin.last n) = 1 := div_self hlast
  have hMb (i : Fin (n + 1)) : ∑ j, M i j * b j = 0 := by
    simp_rw [b, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, hrow, zero_mul]
  have hNσdet : (σ.mapMatrix N).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact fun h0 ↦ hN (σ.injective (by simpa using h0))
  have hdiff : σ.mapMatrix N *ᵥ (fun j : Fin n ↦ σ (b j.castSucc) - b j.castSucc) = 0 := by
    ext i
    have hσ := congrArg σ (hMb i.castSucc)
    have hnext := hMb i.succ
    have hshift (j : Fin (n + 1)) : σ (M i.castSucc j) = M i.succ j := by
      simp [M, Function.iterate_succ_apply']
    have hσ' : ∑ j, M i.succ j * σ (b j) = 0 := by
      simpa only [map_sum, map_mul, hshift, map_zero] using hσ
    have hsub : ∑ j : Fin (n + 1), M i.succ j * (σ (b j) - b j) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, hσ', hnext, sub_self]
    rw [Fin.sum_univ_castSucc, hb, map_one, sub_self, mul_zero, add_zero] at hsub
    have hNentry (j : Fin n) : (σ.mapMatrix N) i j = M i.succ j.castSucc := by
      simp [M, N, Function.iterate_succ_apply']
    simpa [Matrix.mulVec, dotProduct, hNentry] using hsub
  have hdiff_zero := Matrix.eq_zero_of_mulVec_eq_zero hNσdet hdiff
  have hfix_b (j : Fin (n + 1)) : σ (b j) = b j := by
    refine Fin.lastCases ?_ (fun i ↦ sub_eq_zero.mp (congrFun hdiff_zero i)) j
    rw [hb, map_one]
  choose a ha using fun j ↦ hconst (b j) (hfix_b j)
  have hrel : ∑ j, a j • f j = 0 := by
    simpa [M, ← ha, Algebra.smul_def, mul_comm] using hMb 0
  exact ⟨a, hrel, by rw [ha, hb]⟩

/-- Over a field $K$ with endomorphism $\sigma : K \to K$, if every $\sigma$-fixed element of $K$
belongs to the image of a scalar semiring $F_0$, then any $F_0$-linearly independent family has
nonzero Casorati determinant. -/
theorem casorati_ne_zero_of_linearIndependent {F₀ K : Type*} [CommSemiring F₀] [Field K]
    [Algebra F₀ K] (σ : K →+* K)
    (hconst : ∀ x : K, σ x = x → ∃ c : F₀, algebraMap F₀ K c = x)
    {n : ℕ} {f : Fin n → K} (hf : LinearIndependent F₀ f) :
    σ.casorati f ≠ 0 := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    intro hdet
    rw [casorati_def] at hdet
    have hN : (σ.casoratiMatrix (fun j : Fin n ↦ f j.castSucc)).det ≠ 0 := by
      simpa only [casorati_def, Function.comp_def] using
        ih (hf.comp Fin.castSucc (Fin.castSucc_injective n))
    obtain ⟨a, hrel, hlast⟩ := exists_smul_eq_zero_of_casorati_eq_zero σ hconst hN hdet
    have hazero := Fintype.linearIndependent_iffₛ.mp hf a 0 (by simpa using hrel) (Fin.last n)
    simp [hazero] at hlast

/-- Field-level Casorati criterion: for an algebra of fields $F_0 \to K$ and a ring endomorphism
$\sigma : K \to K$ whose fixed locus is exact image of $F_0$, a finite family
$f : \mathrm{Fin}\, n \to K$ has nonzero Casorati determinant if and only if $f$ is linearly
independent over $F_0$. -/
theorem casorati_ne_zero_iff {F₀ K : Type*} [Field F₀] [Field K] [Algebra F₀ K] (σ : K →+* K)
    (hfix : ∀ x : K, σ x = x ↔ ∃ c : F₀, algebraMap F₀ K c = x)
    {n : ℕ} (f : Fin n → K) :
    σ.casorati f ≠ 0 ↔ LinearIndependent F₀ f :=
  ⟨σ.linearIndependent_of_casorati_ne_zero (fun c ↦ (hfix (algebraMap F₀ K c)).mpr ⟨c, rfl⟩),
    σ.casorati_ne_zero_of_linearIndependent fun x hx ↦ (hfix x).mp hx⟩

/-- Specialization of the Casorati criterion to the canonical fixed subfield
`σ.eqLocusField (RingHom.id K)` of a difference field $(K, \sigma)$. -/
theorem casorati_ne_zero_iff_eqLocusField {K : Type*} [Field K] (σ : K →+* K)
    {n : ℕ} (f : Fin n → K) :
    σ.casorati f ≠ 0 ↔ LinearIndependent (σ.eqLocusField (RingHom.id K)) f := by
  refine σ.casorati_ne_zero_iff (fun x ↦ ?_) f
  refine ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, ?_⟩
  rintro ⟨⟨c, hc⟩, rfl⟩
  exact hc

section LinearDiffKer

variable {K : Type*} [Field K]

/-- The solution space in $K$ of the monic order-$m$ homogeneous linear difference equation
$\sigma^m(y) + \sum_{r < m} a_r \sigma^r(y) = 0$, as a submodule over the fixed subfield
`σ.eqLocusField (RingHom.id K)`. -/
def linearDiffKer (σ : K →+* K) {m : ℕ} (a : Fin m → K) :
    Submodule (σ.eqLocusField (RingHom.id K)) K where
  carrier := {y : K | (σ^[m]) y + ∑ r : Fin m, a r * (σ^[r.val]) y = 0}
  add_mem' {x y} hx hy := by
    change (σ^[m]) (x + y) + ∑ r : Fin m, a r * (σ^[r.val]) (x + y) = 0
    simp only [iterate_map_add, mul_add, Finset.sum_add_distrib]
    have hxy : ((σ^[m]) x + (σ^[m]) y) +
        (∑ r : Fin m, a r * (σ^[r.val]) x + ∑ r : Fin m, a r * (σ^[r.val]) y) =
        ((σ^[m]) x + ∑ r : Fin m, a r * (σ^[r.val]) x) +
          ((σ^[m]) y + ∑ r : Fin m, a r * (σ^[r.val]) y) := by ring
    rw [hxy, hx, hy, add_zero]
  zero_mem' := by simp [iterate_map_zero]
  smul_mem' c y hy := by
    change (σ^[m]) (c.val * y) + ∑ r : Fin m, a r * (σ^[r.val]) (c.val * y) = 0
    have hc_iter : ∀ k : ℕ, (σ^[k]) c.val = c.val := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih =>
        have hc : σ c.val = c.val := c.property
        rw [Function.iterate_succ_apply', ih, hc]
    simp only [iterate_map_mul, hc_iter]
    have hmul : c.val * (σ^[m]) y + ∑ r : Fin m, a r * (c.val * (σ^[r.val]) y) =
        c.val * ((σ^[m]) y + ∑ r : Fin m, a r * (σ^[r.val]) y) := by
      rw [mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hmul, hy, mul_zero]

/-- Underlying set characterization of `RingHom.linearDiffKer`. -/
theorem linearDiffKer_def (σ : K →+* K) {m : ℕ} (a : Fin m → K) :
    (σ.linearDiffKer a : Set K) =
      {y : K | (σ^[m]) y + ∑ r : Fin m, a r * (σ^[r.val]) y = 0} :=
  rfl

/-- Membership characterization for `RingHom.linearDiffKer`. -/
@[simp, grind =]
theorem mem_linearDiffKer_iff (σ : K →+* K) {m : ℕ} (a : Fin m → K) {y : K} :
    y ∈ σ.linearDiffKer a ↔ (σ^[m]) y + ∑ r : Fin m, a r * (σ^[r.val]) y = 0 :=
  Iff.rfl

private theorem casorati_eq_zero_of_mem_linearDiffKer_succ (σ : K →+* K) {m : ℕ} (a : Fin m → K)
    {g : Fin (m + 1) → K} (hg : ∀ j, g j ∈ σ.linearDiffKer a) :
    σ.casorati g = 0 := by
  classical
  rw [casorati_def, ← Matrix.det_transpose]
  let v : Fin (m + 1) → K := Fin.lastCases 1 a
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, ?_, ?_⟩
  · intro h0
    have h1 : v (Fin.last m) = 0 := congrFun h0 (Fin.last m)
    simp [v] at h1
  · ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, casoratiMatrix_apply,
      Pi.zero_apply]
    dsimp only [v]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.lastCases_last, Fin.lastCases_castSucc, Fin.val_last, Fin.val_castSucc, mul_one]
    have hj := (σ.mem_linearDiffKer_iff a).mp (hg j)
    have hcomm : (∑ i : Fin m, (σ^[i.val]) (g j) * a i) + (σ^[m]) (g j) =
        (σ^[m]) (g j) + ∑ i : Fin m, a i * (σ^[i.val]) (g j) := by
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    exact hcomm.trans hj

private theorem not_linearIndependent_fin_succ_linearDiffKer (σ : K →+* K) {m : ℕ}
    (a : Fin m → K) (f : Fin (m + 1) → σ.linearDiffKer a) :
    ¬ LinearIndependent (σ.eqLocusField (RingHom.id K)) f := by
  intro hf
  have hg : LinearIndependent (σ.eqLocusField (RingHom.id K)) (fun j ↦ (f j : K)) :=
    hf.map' (σ.linearDiffKer a).subtype (Submodule.ker_subtype _)
  have hne : σ.casorati (fun j ↦ (f j : K)) ≠ 0 :=
    (σ.casorati_ne_zero_iff_eqLocusField _).mpr hg
  exact hne (casorati_eq_zero_of_mem_linearDiffKer_succ σ a fun j ↦ (f j).property)

/-- The solution space `σ.linearDiffKer a` of an order-$m$ homogeneous linear difference equation
over a field $K$ has dimension at most $m$ over the fixed subfield
`σ.eqLocusField (RingHom.id K)`. -/
theorem rank_linearDiffKer_le (σ : K →+* K) {m : ℕ} (a : Fin m → K) :
    Module.rank (σ.eqLocusField (RingHom.id K)) (σ.linearDiffKer a) ≤ (m : Cardinal) := by
  set F := σ.eqLocusField (RingHom.id K)
  set V := σ.linearDiffKer a
  by_contra! hlt
  have hle : ((m + 1 : ℕ) : Cardinal) ≤ Module.rank F V := by
    by_cases hfin : Module.rank F V < Cardinal.aleph0
    · obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hfin
      rw [hn] at hlt ⊢
      exact Nat.cast_le.mpr (Nat.succ_le_of_lt (Nat.cast_lt.mp hlt))
    · exact (Cardinal.natCast_lt_aleph0 (n := m + 1)).le.trans (not_lt.mp hfin)
  let b := Module.Basis.ofVectorSpace F V
  have hcard : Cardinal.mk (ULift (Fin (m + 1))) ≤
      Cardinal.mk (Module.Basis.ofVectorSpaceIndex F V) := by
    rw [Cardinal.mk_uLift, Cardinal.mk_fin, Cardinal.lift_natCast, b.mk_eq_rank'']
    exact hle
  rw [Cardinal.le_def] at hcard
  obtain ⟨e⟩ := hcard
  have hli : LinearIndependent F (fun j : Fin (m + 1) ↦ b (e (ULift.up j))) :=
    (b.linearIndependent.comp e e.injective).comp ULift.up ULift.up_injective
  exact not_linearIndependent_fin_succ_linearDiffKer σ a _ hli

/-- The solution space `σ.linearDiffKer a` is finite-dimensional over the fixed subfield
`σ.eqLocusField (RingHom.id K)`. -/
instance instFiniteLinearDiffKer (σ : K →+* K) {m : ℕ} (a : Fin m → K) :
    Module.Finite (σ.eqLocusField (RingHom.id K)) (σ.linearDiffKer a) :=
  Module.rank_lt_aleph0_iff.mp
    ((σ.rank_linearDiffKer_le a).trans_lt Cardinal.natCast_lt_aleph0)

/-- The solution space `σ.linearDiffKer a` achieves the maximal rank $m$ over the fixed subfield
`σ.eqLocusField (RingHom.id K)` if and only if there exists a fundamental tuple of $m$ solutions in
$K$ with nonzero Casorati determinant. -/
theorem rank_linearDiffKer_eq_iff (σ : K →+* K) {m : ℕ} (a : Fin m → K) :
    Module.rank (σ.eqLocusField (RingHom.id K)) (σ.linearDiffKer a) = (m : Cardinal) ↔
      ∃ f : Fin m → K, (∀ j, f j ∈ σ.linearDiffKer a) ∧ σ.casorati f ≠ 0 := by
  set F := σ.eqLocusField (RingHom.id K)
  set V := σ.linearDiffKer a
  refine ⟨fun hrank ↦ ?_, fun ⟨f, hf, hcas⟩ ↦ ?_⟩
  · let b := Module.Basis.ofVectorSpace F V
    have hcard : Cardinal.mk (ULift (Fin m)) =
        Cardinal.mk (Module.Basis.ofVectorSpaceIndex F V) := by
      rw [Cardinal.mk_uLift, Cardinal.mk_fin, Cardinal.lift_natCast, b.mk_eq_rank'']
      exact hrank.symm
    obtain ⟨e⟩ := Cardinal.eq.mp hcard
    let f₀ : Fin m → V := fun j ↦ b (e (ULift.up j))
    have hf₀ : LinearIndependent F f₀ :=
      (b.linearIndependent.comp e e.injective).comp ULift.up ULift.up_injective
    have hg : LinearIndependent F (fun j ↦ (f₀ j : K)) :=
      hf₀.map' V.subtype (Submodule.ker_subtype _)
    exact ⟨fun j ↦ (f₀ j : K), fun j ↦ (f₀ j).property,
      (σ.casorati_ne_zero_iff_eqLocusField _).mpr hg⟩
  · have hli_K : LinearIndependent F f := (σ.casorati_ne_zero_iff_eqLocusField f).mp hcas
    let f₀ : Fin m → V := fun j ↦ ⟨f j, hf j⟩
    have hli_V : LinearIndependent F f₀ := LinearIndependent.of_comp V.subtype hli_K
    have hge : (m : Cardinal) ≤ Module.rank F V := by
      simpa using hli_V.cardinal_lift_le_rank
    exact le_antisymm (σ.rank_linearDiffKer_le a) hge

end LinearDiffKer

end CasoratiFieldCriterion

section SeparationWitnesses

/-- The squaring endomorphism $X \mapsto X^2$ on the nontrivial polynomial ring
$\mathbb{Q}[X]$. -/
noncomputable def polyRatSqEndo : Polynomial ℚ →+* Polynomial ℚ :=
  (Polynomial.expand ℚ 2).toRingHom

/-- Definitional equality for `RingHom.polyRatSqEndo`. -/
theorem polyRatSqEndo_def : polyRatSqEndo = (Polynomial.expand ℚ 2).toRingHom :=
  rfl

/-- The squaring endomorphism $X \mapsto X^2$ on $\mathbb{Q}[X]$ is not inversive because $X$ has
no preimage. -/
theorem not_isInversive_polyRatSqEndo : ¬ polyRatSqEndo.IsInversive := by
  intro hinv
  obtain ⟨p, hp⟩ := hinv.surjective Polynomial.X
  have h1 : (polyRatSqEndo p).eval 1 = p.eval (1 ^ 2) := Polynomial.expand_eval 2 p 1
  have hm1 : (polyRatSqEndo p).eval (-1) = p.eval ((-1) ^ 2) := Polynomial.expand_eval 2 p (-1)
  have heq : (polyRatSqEndo p).eval 1 = (polyRatSqEndo p).eval (-1) := by
    rw [h1, hm1]
    norm_num
  rw [hp, Polynomial.eval_X, Polynomial.eval_X] at heq
  norm_num at heq

/-- Although `polyRatSqEndo` is not inversive, its canonical morphism into its inversive hull is
injective. -/
theorem injective_toInversiveHull_polyRatSqEndo :
    Function.Injective polyRatSqEndo.toInversiveHull :=
  (polyRatSqEndo.injective_toInversiveHull_iff).mpr (Polynomial.expand_injective (by norm_num))

/-- The canonical automorphism on the inversive hull of `polyRatSqEndo` is inversive. -/
theorem isInversive_inversiveHullAut_polyRatSqEndo :
    (polyRatSqEndo.inversiveHullAut :
      polyRatSqEndo.InversiveHull →+* polyRatSqEndo.InversiveHull).IsInversive :=
  polyRatSqEndo.isInversive_inversiveHullAut

/-- The unit shift endomorphism $X \mapsto X + 1$ on the nontrivial polynomial ring
$\mathbb{Q}[X]$. -/
noncomputable def polyRatShiftEndo : Polynomial ℚ →+* Polynomial ℚ :=
  (Polynomial.aeval (Polynomial.X + 1 : Polynomial ℚ)).toRingHom

/-- Definitional equality for `RingHom.polyRatShiftEndo`. -/
theorem polyRatShiftEndo_def :
    polyRatShiftEndo = (Polynomial.aeval (Polynomial.X + 1 : Polynomial ℚ)).toRingHom :=
  rfl

/-- The unit shift endomorphism $X \mapsto X + 1$ on $\mathbb{Q}[X]$ is inversive, with explicit
inverse $X \mapsto X - 1$. -/
theorem isInversive_polyRatShiftEndo : polyRatShiftEndo.IsInversive := by
  let unshift : Polynomial ℚ →+* Polynomial ℚ :=
    (Polynomial.aeval (Polynomial.X - 1 : Polynomial ℚ)).toRingHom
  refine Function.bijective_iff_has_inverse.mpr ⟨unshift, fun p ↦ ?_, fun p ↦ ?_⟩
  · have hcomp : unshift.comp polyRatShiftEndo = RingHom.id (Polynomial ℚ) := by
      apply Polynomial.ringHom_ext'
      · ext q
        simp [polyRatShiftEndo, unshift]
      · simp [polyRatShiftEndo, unshift]
    exact RingHom.congr_fun hcomp p
  · have hcomp : polyRatShiftEndo.comp unshift = RingHom.id (Polynomial ℚ) := by
      apply Polynomial.ringHom_ext'
      · ext q
        simp [polyRatShiftEndo, unshift]
      · simp [polyRatShiftEndo, unshift]
    exact RingHom.congr_fun hcomp p

/-- Under the shift $X \mapsto X + 1$ on $\mathbb{Q}[X]$, the family $(1, X)$ has nonzero Casorati
determinant equal to $1$. -/
theorem casorati_polyRatShiftEndo_one_X_ne_zero :
    polyRatShiftEndo.casorati ![1, Polynomial.X] ≠ 0 := by
  have hcas : polyRatShiftEndo.casorati ![1, Polynomial.X] = 1 := by
    rw [casorati_pair]
    simp [polyRatShiftEndo]
  rw [hcas]
  exact one_ne_zero

/-- Under the shift $X \mapsto X + 1$ on $\mathbb{Q}[X]$, the scalar-dependent family $(1, 2)$ has
zero Casorati determinant. -/
theorem casorati_polyRatShiftEndo_one_two_eq_zero :
    polyRatShiftEndo.casorati ![1, 2] = 0 := by
  rw [casorati_pair]
  simp [polyRatShiftEndo, map_ofNat]

end SeparationWitnesses

end RingHom
