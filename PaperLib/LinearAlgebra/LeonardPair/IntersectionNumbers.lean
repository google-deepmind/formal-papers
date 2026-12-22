module

public import PaperLib.LinearAlgebra.LeonardPair.SplitBasis

/-!
# Intersection Numbers, Bipartite Systems, and Off-Diagonal Product Formulas

Diagonal trace sequences, bipartite Leonard systems and pairs, dual-projection and Krylov adapted
bases, intersection numbers, and Terwilliger's closed-form product formulas for bundled Leonard
systems $\Phi = (A; \{E_i\}_{i=0}^d; A^*; \{E^*_i\}_{i=0}^d)$ over an arbitrary field $K$, proved
under standard Lean axioms:

1. **Diagonal traces and bipartite systems** (`Module.End.LeonardSys.interA`,
   `Module.End.LeonardSys.IsBipartite`, `Module.End.FormsLeonardPair.IsBipartite`): trace formula
   $a_i = \mathrm{tr}(A E^*_i)$, trace sum $\sum_i a_i = \sum_i \theta_i$, symmetry/affine
   transport, and invariance across associated Leonard systems.
2. **Parameter-array formulas and split-sequence differences**: expressions for $a_i$ via
   $(\theta_i, \theta^*_i, \varphi_i)$ and $(\theta_i, \theta^*_i, \phi_i)$, telescoping identities
   for $\varphi_i - \phi_i$ and $\varphi_i - \phi_{d-i+1}$, and $a_0$-parameterizations.
3. **Dual-projection basis, intersection numbers, Krylov basis, and product formulas**
   (`Module.End.LeonardSys.dualProjBasis`, `Module.End.LeonardSys.interB`,
   `Module.End.LeonardSys.interC`, `Module.End.LeonardSys.interX`,
   `Module.End.LeonardSys.krylovProjBasis`): nonvanishing $\mathrm{tr}(E^*_i E_0) \neq 0$, row sums
   $c_i + a_i + b_i = \theta_0$, off-diagonal products $x_i = b_{i-1} c_i \neq 0$, Krylov
   normalization, and closed-form product formulas for $b_{i-1}$, $c_i$, and $x_i$.

## Main declarations

- `Module.End.LeonardSys.interA`, `Module.End.LeonardSys.IsBipartite`,
  `Module.End.FormsLeonardPair.IsBipartite`, `Module.End.LeonardSys.sum_interA_eq_sum_theta`,
  `Module.End.FormsLeonardPair.isBipartite_iff_forall`.
- `Module.End.LeonardSys.interA_zero_eq_theta_add`, `Module.End.LeonardSys.interA_eq_theta_add`,
  `Module.End.LeonardSys.interA_last_eq_theta_add`,
  `Module.End.LeonardSys.firstSplitSeq_sub_secondSplitSeq`,
  `Module.End.LeonardSys.firstSplitSeq_sub_secondSplitSeq_rev`,
  `Module.End.LeonardSys.interA_last_eq_of_interA_zero`.
- `Module.End.LeonardSys.trace_Estar_mul_E_zero_ne_zero`, `Module.End.LeonardSys.dualProjBasis`,
  `Module.End.LeonardSys.interB`, `Module.End.LeonardSys.interC`, `Module.End.LeonardSys.interX`,
  `Module.End.LeonardSys.interC_add_interA_add_interB`,
  `Module.End.LeonardSys.interX_eq_interB_mul_interC`, `Module.End.LeonardSys.krylovProjBasis`,
  `Module.End.LeonardSys.interB_eq_firstSplitSeq_mul`,
  `Module.End.LeonardSys.interC_eq_secondSplitSeq_mul`,
  `Module.End.LeonardSys.interX_eq_splitSeq_mul`.

## References

* P. Terwilliger, *Linear Algebra Appl.* 387 (2004), 235–276.
* Kazumasa Nomura, Paul Terwilliger, *Compatibility and companions for Leonard pairs*,
  arXiv:2112.13326 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Finset Polynomial
open scoped Matrix

namespace Module.End

section SplitPolyEval
variable {K : Type*} [Field K] {d : ℕ}
/-- Evaluating `tauPoly θ m` at `θ j` with `(j : ℕ) < m` yields `0`. -/
theorem eval_tauPoly_eq_zero_of_lt {n : ℕ} (θ : Fin n → K) {j : Fin n} {m : ℕ}
    (hjm : (j : ℕ) < m) : (tauPoly θ m).eval (θ j) = 0 := by
  rw [tauPoly_def, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjm⟩) (by simp)
/-- When `θ` is injective, `(tauPoly θ m).eval (θ i) ≠ 0` whenever `m ≤ (i : ℕ)`. -/
theorem eval_tauPoly_ne_zero {n : ℕ} {θ : Fin n → K} (hθ : Function.Injective θ)
    (i : Fin n) {m : ℕ} (hm : m ≤ (i : ℕ)) : (tauPoly θ m).eval (θ i) ≠ 0 := by
  rw [tauPoly_def, Polynomial.eval_prod, Finset.prod_ne_zero_iff]; intro j hj
  have hji : i ≠ j := Fin.ne_of_val_ne (by have := (Finset.mem_filter.mp hj).2; omega)
  simp [sub_ne_zero.mpr (hθ.ne hji)]
/-- When `θ : Fin (d + 1) → K` is injective, `(etaPoly θ m).eval (θ i) ≠ 0` for `m ≤ d - i`. -/
theorem eval_etaPoly_ne_zero {θ : Fin (d + 1) → K} (hθ : Function.Injective θ)
    (i : Fin (d + 1)) {m : ℕ} (hm : m ≤ d - (i : ℕ)) : (etaPoly θ m).eval (θ i) ≠ 0 := by
  have hrev : θ i = (θ ∘ Fin.rev) (Fin.rev i) := by simp
  rw [etaPoly_def, hrev]
  exact eval_tauPoly_ne_zero (hθ.comp Fin.revPerm.injective) (Fin.rev i) (by simp [hm])
end SplitPolyEval

section Helpers
variable {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup V'] [Module K V'] {n d : ℕ} {A : Module.End K V} {E : Fin n → Module.End K V}

private lemma end_mul_apply (f g : Module.End K V) (x : V) : (f * g) x = f (g x) := rfl
private lemma end_one_apply (x : V) : (1 : Module.End K V) x = x := rfl
private lemma sandwich_self_eq_trace_smul (hE : IsPrimIdempotentOrdering A E)
    (X : Module.End K V) (i : Fin n) : E i * X * E i = LinearMap.trace K V (X * E i) • E i := by
  have : FiniteDimensional K V := hE.finiteDimensional
  have hs := hE.sandwich_self_eq_smul hE.someBasis_mem_range X i
  have htr : LinearMap.trace K V (X * E i) =
      LinearMap.toMatrix hE.someBasis hE.someBasis X i i := by
    calc LinearMap.trace K V (X * E i)
        = LinearMap.trace K V ((X * E i) * E i) := by rw [mul_assoc, hE.mul_self i]
      _ = LinearMap.trace K V (E i * X * E i) := by
          rw [LinearMap.trace_mul_comm K (X * E i) (E i), mul_assoc]
      _ = _ := by rw [hs, map_smul, hE.trace_eq_one i, smul_eq_mul, mul_one]
  rw [htr, ← hs]
private lemma toMatrix_diag_eq_trace_mul (hE : IsPrimIdempotentOrdering A E)
    {b : Module.Basis (Fin n) K V} (hb : ∀ i : Fin n, b i ∈ LinearMap.range (E i))
    (X : Module.End K V) (i : Fin n) :
    LinearMap.toMatrix b b X i i = LinearMap.trace K V (X * E i) := by
  have h1 := hE.sandwich_self_eq_smul hb X i; rw [sandwich_self_eq_trace_smul hE X i] at h1
  exact (smul_left_injective K (hE.ne_zero i) h1).symm
private lemma trace_mul_primIdempotent_map_algEquiv (hE : IsPrimIdempotentOrdering A E)
    (σ : Module.End K V ≃ₐ[K] Module.End K V') (X : Module.End K V) (i : Fin n) :
    LinearMap.trace K V' (σ X * σ (E i)) = LinearMap.trace K V (X * E i) := by
  have h1 := congrArg σ (sandwich_self_eq_trace_smul hE X i); simp only [map_mul, map_smul] at h1
  have h2 := sandwich_self_eq_trace_smul (hE.map_algEquiv σ) (σ X) i
  simp only [Function.comp_apply] at h2
  exact smul_left_injective K ((hE.map_algEquiv σ).ne_zero i) (h2.symm.trans h1)
private noncomputable def adaptedBasisAtZero {B : Module.End K V} {F : Fin (d + 1) → Module.End K V}
    (hF : IsPrimIdempotentOrdering B F) {v : V} (hv_mem : v ∈ LinearMap.range (F 0))
    (hv_ne : v ≠ 0) : Module.Basis (Fin (d + 1)) K V :=
  hF.basisOfMemRange (fun i ↦ if i = 0 then v else hF.someBasis i)
    (fun i ↦ by split_ifs with hi; exacts [hi ▸ hv_mem, hF.someBasis_mem_range i])
    (fun i ↦ by split_ifs with hi; exacts [hv_ne, hF.someBasis.ne_zero i])
private lemma adaptedBasisAtZero_zero {B : Module.End K V} {F : Fin (d + 1) → Module.End K V}
    (hF : IsPrimIdempotentOrdering B F) {v : V} (hv_mem : v ∈ LinearMap.range (F 0))
    (hv_ne : v ≠ 0) : adaptedBasisAtZero hF hv_mem hv_ne 0 = v := by simp [adaptedBasisAtZero]
private lemma adaptedBasisAtZero_mem_range {B : Module.End K V} {F : Fin (d + 1) → Module.End K V}
    (hF : IsPrimIdempotentOrdering B F) {v : V} (hv_mem : v ∈ LinearMap.range (F 0))
    (hv_ne : v ≠ 0) (i : Fin (d + 1)) :
    adaptedBasisAtZero hF hv_mem hv_ne i ∈ LinearMap.range (F i) := by
  simp only [adaptedBasisAtZero, IsPrimIdempotentOrdering.basisOfMemRange_apply]
  split_ifs with hi; exacts [hi ▸ hv_mem, hF.someBasis_mem_range i]
private lemma repr_sum_fin {α : Type*} (B : Module.Basis (Fin n) K V) (s : Finset α)
    (f : α → V) (j : Fin n) : B.repr (∑ x ∈ s, f x) j = ∑ x ∈ s, B.repr (f x) j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]
private lemma splitUpperBidiag_mul_superdiag (θstar : Fin (d + 1) → K) (φ : Fin d → K)
    (P : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (m : Fin d) :
    (Matrix.splitUpperBidiag θstar φ * P) m.castSucc m.succ =
      θstar m.castSucc * P m.castSucc m.succ + φ m * P m.succ m.succ := by
  have hne : m.succ ≠ m.castSucc := Fin.ne_of_val_ne (by simp [Fin.val_castSucc])
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ m.castSucc),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)]
  have h0 : ∑ x ∈ (Finset.univ.erase m.castSucc).erase m.succ,
      Matrix.splitUpperBidiag θstar φ m.castSucc x * P x m.succ = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rcases Finset.mem_erase.mp hx with ⟨hxs, hx1⟩
      have hsup : (m.castSucc : ℕ) + 1 ≠ (x : ℕ) := fun h ↦
        hxs (Fin.ext (by simp [← h, Fin.val_castSucc]))
      rw [Matrix.splitUpperBidiag_eq_zero_of_ne _ _ (Finset.mem_erase.mp hx1).1.symm hsup, zero_mul]
  rw [h0, add_zero, Matrix.splitUpperBidiag_diag, Matrix.splitUpperBidiag_superdiag]
private lemma mul_splitUpperBidiag_superdiag (P : Matrix (Fin (d + 1)) (Fin (d + 1)) K)
    (θstar : Fin (d + 1) → K) (φ : Fin d → K) (m : Fin d) :
    (P * Matrix.splitUpperBidiag θstar φ) m.castSucc m.succ =
      P m.castSucc m.castSucc * φ m + P m.castSucc m.succ * θstar m.succ := by
  have hne : m.succ ≠ m.castSucc := Fin.ne_of_val_ne (by simp [Fin.val_castSucc])
  rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ m.castSucc),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)]
  have h0 : ∑ x ∈ (Finset.univ.erase m.castSucc).erase m.succ,
      P m.castSucc x * Matrix.splitUpperBidiag θstar φ x m.succ = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rcases Finset.mem_erase.mp hx with ⟨hxs, hx1⟩
      have hsup : (x : ℕ) + 1 ≠ (m.succ : ℕ) := fun h ↦ (Finset.mem_erase.mp hx1).1
        (Fin.ext (by simp [Fin.val_succ] at h; simp [Fin.val_castSucc]; omega))
      rw [Matrix.splitUpperBidiag_eq_zero_of_ne _ _ hxs hsup, mul_zero]
  rw [h0, add_zero, Matrix.splitUpperBidiag_superdiag, Matrix.splitUpperBidiag_diag]
private lemma splitLowerBidiag_mul_diag (θ : Fin (d + 1) → K)
    (P : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (r : Fin (d + 1)) :
    (Matrix.splitLowerBidiag θ * P) r r =
      θ r * P r r + if hr : 0 < (r : ℕ) then P ⟨(r : ℕ) - 1, by omega⟩ r else 0 := by
  rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨m, rfl⟩
  · simp only [Matrix.mul_apply, Fin.val_zero, lt_self_iff_false, ↓reduceDIte, add_zero]
    rw [Finset.sum_eq_single 0]
    · rw [Matrix.splitLowerBidiag_diag]
    · intro x _ hx0; rw [Matrix.splitLowerBidiag_eq_zero_of_ne _ hx0.symm (by simp), zero_mul]
    · simp
  · have hpos : 0 < (m.succ : ℕ) := Nat.succ_pos _
    have hm_eq : (⟨(m.succ : ℕ) - 1, by omega⟩ : Fin (d + 1)) = m.castSucc :=
      Fin.ext (by simp [Fin.val_castSucc])
    have hne : m.castSucc ≠ m.succ := Fin.ne_of_val_ne (by simp [Fin.val_castSucc])
    simp only [hpos, ↓reduceDIte, hm_eq]
    rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ m.succ),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)]
    have h0 : ∑ x ∈ (Finset.univ.erase m.succ).erase m.castSucc,
        Matrix.splitLowerBidiag θ m.succ x * P x m.succ = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        rcases Finset.mem_erase.mp hx with ⟨hxc, hx1⟩
        have hsub : (x : ℕ) + 1 ≠ (m.succ : ℕ) := fun h ↦
          hxc (Fin.ext (by simp [Fin.val_succ] at h; simp [Fin.val_castSucc]; omega))
        rw [Matrix.splitLowerBidiag_eq_zero_of_ne _ (Finset.mem_erase.mp hx1).1.symm hsub, zero_mul]
    rw [h0, add_zero, Matrix.splitLowerBidiag_diag, Matrix.splitLowerBidiag_subdiag, one_mul]
private lemma isTridiagonal_row_sum_mul {M : Matrix (Fin (d + 1)) (Fin (d + 1)) K}
    (hM : M.IsTridiagonal) (f : Fin (d + 1) → K) (i : Fin (d + 1)) :
    ∑ j : Fin (d + 1), M i j * f j =
      (if hi0 : 0 < (i : ℕ) then M i ⟨(i : ℕ) - 1, by omega⟩ * f ⟨(i : ℕ) - 1, by omega⟩
        else 0) + M i i * f i +
      (if hid : (i : ℕ) < d then M i ⟨(i : ℕ) + 1, by omega⟩ * f ⟨(i : ℕ) + 1, by omega⟩
        else 0) := by
  have hterm : ∀ j : Fin (d + 1), M i j * f j =
      (if (j : ℕ) + 1 = (i : ℕ) then M i j * f j else 0) + (if j = i then M i j * f j else 0) +
      (if (i : ℕ) + 1 = (j : ℕ) then M i j * f j else 0) := fun j ↦ by
    by_cases h1 : (j : ℕ) + 1 = (i : ℕ)
    · have h2 : j ≠ i := Fin.ne_of_val_ne (by omega)
      have h3 : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, ite_eq_right_iff.mpr fun h ↦ absurd h h2,
        ite_eq_right_iff.mpr fun h ↦ absurd h h3, add_zero, add_zero]
    · by_cases h2 : j = i
      · subst h2; simp
      · by_cases h3 : (i : ℕ) + 1 = (j : ℕ)
        · simp [h1, h2, h3]
        · have hne : (j : ℕ) ≠ (i : ℕ) := Fin.val_ne_of_ne h2
          simp [h1, h2, h3, Matrix.isTridiagonal_iff.mp hM i j (by omega)]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hs1 : (∑ j : Fin (d + 1), if (j : ℕ) + 1 = (i : ℕ) then M i j * f j else 0) =
      if hi0 : 0 < (i : ℕ) then M i ⟨(i : ℕ) - 1, by omega⟩ * f ⟨(i : ℕ) - 1, by omega⟩
      else 0 := by
    split_ifs with hi0
    · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
      · exact ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp; omega) h
      · intro j _ hj; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp; omega)) hj
      · simp
    · exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr (by omega)
  have hs2 : (∑ j : Fin (d + 1), if j = i then M i j * f j else 0) = M i i * f i := by simp
  have hs3 : (∑ j : Fin (d + 1), if (i : ℕ) + 1 = (j : ℕ) then M i j * f j else 0) =
      if hid : (i : ℕ) < d then M i ⟨(i : ℕ) + 1, by omega⟩ * f ⟨(i : ℕ) + 1, by omega⟩
      else 0 := by
    split_ifs with hid
    · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, by omega⟩]
      · exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
      · intro j _ hj; exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by dsimp; omega)) hj
      · simp
    · exact Finset.sum_eq_zero fun j _ ↦
        ite_eq_right_iff.mpr (by have := i.isLt; have := j.isLt; omega)
  rw [hs1, hs2, hs3]
end Helpers

namespace LeonardSys
section InterAAndBipartite
variable {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup V'] [Module K V'] {d : ℕ}
/-- Diagonal trace sequence $a_i = \mathrm{tr}(A E^*_i)$ ($0 \le i \le d$) of `Φ`. -/
noncomputable def interA (Φ : LeonardSys K V d) (i : Fin (d + 1)) : K :=
  LinearMap.trace K V (Φ.A * Φ.Estar i)
lemma interA_def (Φ : LeonardSys K V d) (i : Fin (d + 1)) :
    Φ.interA i = LinearMap.trace K V (Φ.A * Φ.Estar i) := rfl
/-- Rank-one idempotent sandwich `Φ.Estar i * Φ.A * Φ.Estar i = Φ.interA i • Φ.Estar i`. -/
theorem Estar_mul_A_mul_Estar (Φ : LeonardSys K V d) (i : Fin (d + 1)) :
    Φ.Estar i * Φ.A * Φ.Estar i = Φ.interA i • Φ.Estar i :=
  sandwich_self_eq_trace_smul Φ.isStandardOrdering_Estar.1 Φ.A i
/-- In any `Estar`-adapted basis `b`, `toMatrix b b Φ.A i i = Φ.interA i`. -/
theorem toMatrix_A_diag_of_mem_range_Estar (Φ : LeonardSys K V d)
    {b : Module.Basis (Fin (d + 1)) K V} (hb : ∀ i : Fin (d + 1), b i ∈ LinearMap.range (Φ.Estar i))
    (i : Fin (d + 1)) : LinearMap.toMatrix b b Φ.A i i = Φ.interA i :=
  toMatrix_diag_eq_trace_mul Φ.isStandardOrdering_Estar.1 hb Φ.A i
/-- The sum of `Φ.interA` equals `LinearMap.trace K V Φ.A`. -/
theorem sum_interA_eq_trace (Φ : LeonardSys K V d) :
    ∑ i : Fin (d + 1), Φ.interA i = LinearMap.trace K V Φ.A := by
  simp only [interA_def, ← map_sum, ← Finset.mul_sum, Φ.sum_Estar, mul_one]
/-- Trace identity `∑ i, Φ.interA i = ∑ i, Φ.theta i`. -/
theorem sum_interA_eq_sum_theta (Φ : LeonardSys K V d) :
    ∑ i : Fin (d + 1), Φ.interA i = ∑ i : Fin (d + 1), Φ.theta i := by
  rw [Φ.sum_interA_eq_trace]; conv_lhs => rw [← Φ.sum_theta_smul_E]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, Φ.trace_E i, smul_eq_mul, mul_one]
@[simp, grind =] lemma down_interA (Φ : LeonardSys K V d) (i : Fin (d + 1)) :
    Φ.down.interA i = Φ.interA (Fin.rev i) := by simp [interA_def]
@[simp, grind =] lemma ddown_interA (Φ : LeonardSys K V d) (i : Fin (d + 1)) :
    Φ.ddown.interA i = Φ.interA i := by simp [interA_def]
@[simp, grind =] theorem mapAlgEquiv_interA (Φ : LeonardSys K V d)
    (σ : Module.End K V ≃ₐ[K] Module.End K V') (i : Fin (d + 1)) :
    (Φ.mapAlgEquiv σ).interA i = Φ.interA i :=
  trace_mul_primIdempotent_map_algEquiv Φ.isStandardOrdering_Estar.1 σ Φ.A i
/-- Isomorphic Leonard systems have the same `interA` sequence. -/
theorem IsIsomorphic.interA_eq {Φ : LeonardSys K V d} {Φ' : LeonardSys K V' d}
    (h : Φ.IsIsomorphic Φ') : Φ'.interA = Φ.interA := by
  rcases (isIsomorphic_iff_exists_mapAlgEquiv Φ Φ').mp h with ⟨σ, rfl⟩
  funext i; exact Φ.mapAlgEquiv_interA σ i
@[simp, grind =] theorem affine_interA (Φ : LeonardSys K V d) (ξ ζ ξstar ζstar : K)
    (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0) (i : Fin (d + 1)) :
    (Φ.affine ξ ζ ξstar ζstar hξ hξstar).interA i = ξ * Φ.interA i + ζ := by
  rw [interA_def, affine_A, affine_Estar, add_mul, Algebra.smul_mul_assoc,
    Algebra.algebraMap_eq_smul_one, Algebra.smul_mul_assoc, one_mul, map_add, map_smul, map_smul,
    Φ.trace_Estar i, smul_eq_mul, smul_eq_mul, mul_one, interA_def]
/-- In diameter `0`, `Φ.interA 0 = Φ.theta 0`. -/
theorem interA_zero_of_eq_zero (Φ : LeonardSys K V 0) : Φ.interA 0 = Φ.theta 0 := by
  simpa using Φ.sum_interA_eq_sum_theta
/-- A Leonard system `Φ` is *bipartite* if `Φ.interA i = 0` for all `0 ≤ i ≤ d`. -/
def IsBipartite (Φ : LeonardSys K V d) : Prop := ∀ i : Fin (d + 1), Φ.interA i = 0
lemma isBipartite_def (Φ : LeonardSys K V d) :
    Φ.IsBipartite ↔ ∀ i : Fin (d + 1), Φ.interA i = 0 := Iff.rfl
lemma isBipartite_iff {Φ : LeonardSys K V d} :
    Φ.IsBipartite ↔ ∀ i : Fin (d + 1), Φ.interA i = 0 := Iff.rfl
/-- Bipartiteness is preserved under `LeonardSys.down`. -/
theorem IsBipartite.down {Φ : LeonardSys K V d} (h : Φ.IsBipartite) : Φ.down.IsBipartite :=
  fun i ↦ by rw [down_interA, h]
/-- Bipartiteness is preserved under `LeonardSys.ddown`. -/
theorem IsBipartite.ddown {Φ : LeonardSys K V d} (h : Φ.IsBipartite) : Φ.ddown.IsBipartite :=
  fun i ↦ by rw [ddown_interA, h]
/-- Bipartiteness is preserved under `Φ.down.ddown`. -/
theorem IsBipartite.down_ddown {Φ : LeonardSys K V d} (h : Φ.IsBipartite) :
    Φ.down.ddown.IsBipartite := h.down.ddown
@[simp, grind =] theorem isBipartite_down_iff (Φ : LeonardSys K V d) :
    Φ.down.IsBipartite ↔ Φ.IsBipartite := ⟨fun h ↦ by simpa using h.down, IsBipartite.down⟩
@[simp, grind =] theorem isBipartite_ddown_iff (Φ : LeonardSys K V d) :
    Φ.ddown.IsBipartite ↔ Φ.IsBipartite := ⟨fun h ↦ by simpa using h.ddown, IsBipartite.ddown⟩
/-- Bipartiteness is preserved under `K`-algebra equivalence `mapAlgEquiv`. -/
theorem IsBipartite.mapAlgEquiv {Φ : LeonardSys K V d} (h : Φ.IsBipartite)
    (σ : Module.End K V ≃ₐ[K] Module.End K V') : (Φ.mapAlgEquiv σ).IsBipartite :=
  fun i ↦ by rw [mapAlgEquiv_interA, h]
@[simp, grind =] theorem isBipartite_mapAlgEquiv_iff (Φ : LeonardSys K V d)
    (σ : Module.End K V ≃ₐ[K] Module.End K V') :
    (Φ.mapAlgEquiv σ).IsBipartite ↔ Φ.IsBipartite :=
  ⟨fun h i ↦ by rw [← Φ.mapAlgEquiv_interA σ i, h i], fun h ↦ h.mapAlgEquiv σ⟩
end InterAAndBipartite
end LeonardSys

namespace FormsLeonardPair
section BipartitePair
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
/-- A Leonard pair `(A, Astar)` is *bipartite* if an associated Leonard system is bipartite. -/
def IsBipartite {A Astar : Module.End K V} (_ : FormsLeonardPair A Astar) : Prop :=
  ∃ (d : ℕ) (Φ : LeonardSys K V d), Φ.A = A ∧ Φ.Astar = Astar ∧ Φ.IsBipartite
lemma isBipartite_def {A Astar : Module.End K V} (hLP : FormsLeonardPair A Astar) :
    hLP.IsBipartite ↔
      ∃ (d : ℕ) (Φ : LeonardSys K V d), Φ.A = A ∧ Φ.Astar = Astar ∧ Φ.IsBipartite := Iff.rfl
/-- `hLP.IsBipartite` holds iff some Leonard system associated with `(A, Astar)` is bipartite. -/
theorem isBipartite_iff {A Astar : Module.End K V} {hLP : FormsLeonardPair A Astar} :
    hLP.IsBipartite ↔
      ∃ (d : ℕ) (Φ : LeonardSys K V d), Φ.A = A ∧ Φ.Astar = Astar ∧ Φ.IsBipartite := Iff.rfl
/-- `hLP.IsBipartite` holds iff *every* Leonard system associated with `(A, Astar)` is bipartite. -/
theorem isBipartite_iff_forall {A Astar : Module.End K V} (hLP : FormsLeonardPair A Astar) :
    hLP.IsBipartite ↔
      ∀ (d : ℕ) (Φ : LeonardSys K V d), Φ.A = A → Φ.Astar = Astar → Φ.IsBipartite := by
  rw [isBipartite_iff]
  refine ⟨fun ⟨d₀, Φ₀, hA₀, hAs₀, hB₀⟩ d Φ hA hAs ↦ ?_, fun hall ↦ ?_⟩
  · obtain rfl : d = d₀ := Nat.succ.inj (Φ.finrank_eq.symm.trans Φ₀.finrank_eq)
    rcases Φ₀.eq_of_associated (hA.trans hA₀.symm) (hAs.trans hAs₀.symm) with
      rfl | rfl | rfl | rfl
    exacts [hB₀, hB₀.down, hB₀.ddown, hB₀.down_ddown]
  · rcases hLP.exists_leonardSys with ⟨d, Φ, hA, hAs⟩; exact ⟨d, Φ, hA, hAs, hall d Φ hA hAs⟩
end BipartitePair
end FormsLeonardPair

namespace LeonardSys
section InterAParamFormulas
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {d : ℕ}

private lemma upperTri_pow_and_diag {n : ℕ} {U : Matrix (Fin n) (Fin n) K}
    (hU : ∀ r c : Fin n, (c : ℕ) < (r : ℕ) → U r c = 0) (m : ℕ) :
    (∀ r c : Fin n, (c : ℕ) < (r : ℕ) → (U ^ m) r c = 0) ∧
      ∀ r : Fin n, (U ^ m) r r = (U r r) ^ m := by
  induction m with
  | zero =>
    exact ⟨fun r c hcr ↦ by rw [pow_zero, Matrix.one_apply_ne (Fin.ne_of_val_ne (by omega))],
      fun _ ↦ by simp⟩
  | succ m ih =>
    refine ⟨fun r c hcr ↦ ?_, fun r ↦ ?_⟩
    · rw [pow_succ, Matrix.mul_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hkr : (k : ℕ) < (r : ℕ)
      · rw [ih.1 r k hkr, zero_mul]
      · rw [hU k c (by omega), mul_zero]
    · rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single r]
      · rw [ih.2 r, pow_succ]
      · intro k _ hkr; by_cases hlt : (k : ℕ) < (r : ℕ)
        · rw [ih.1 r k hlt, zero_mul]
        · rw [hU k r (by have := Fin.val_ne_of_ne hkr; omega), mul_zero]
      · simp
private lemma aeval_upperTri_diag {n : ℕ} {U : Matrix (Fin n) (Fin n) K}
    (hU : ∀ r c : Fin n, (c : ℕ) < (r : ℕ) → U r c = 0) (p : K[X]) (r : Fin n) :
    (Polynomial.aeval U p) r r = p.eval (U r r) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [ihp, ihq]
  | monomial m a =>
    rw [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      Matrix.smul_apply, smul_eq_mul, (upperTri_pow_and_diag hU m).2 r]
private lemma toMatrix_aeval_eq {n : ℕ} (b : Module.Basis (Fin n) K V) (T : Module.End K V)
    (p : K[X]) : LinearMap.toMatrix b b (Polynomial.aeval T p) =
      Polynomial.aeval (LinearMap.toMatrix b b T) p := by
  let e := LinearMap.toMatrixAlgEquiv b; change e (Polynomial.aeval T p) = Polynomial.aeval (e T) p
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp [ihp, ihq]
  | monomial m a => simp [aeval_monomial, Algebra.algebraMap_eq_smul_one]
private lemma toMatrix_Estar_diag_of_isSplitBasis (Φ : LeonardSys K V d)
    {w : Module.Basis (Fin (d + 1)) K V} (hw : Φ.IsSplitBasis w Φ.firstSplitSeq)
    (i r : Fin (d + 1)) : LinearMap.toMatrix w w (Φ.Estar i) r r = if i = r then 1 else 0 := by
  have hU : ∀ a c : Fin (d + 1), (c : ℕ) < (a : ℕ) →
      Matrix.splitUpperBidiag Φ.thetaStar Φ.firstSplitSeq a c = 0 := fun a c _ ↦
    Matrix.splitUpperBidiag_eq_zero_of_ne Φ.thetaStar Φ.firstSplitSeq
      (Fin.ne_of_val_ne (by omega)) (by omega)
  rw [Φ.Estar_eq_primitiveIdempotent i, primitiveIdempotent_def, toMatrix_aeval_eq, hw.2,
    aeval_upperTri_diag hU, Matrix.splitUpperBidiag_diag,
    eval_lagrangePoly Φ.injective_thetaStar i r]
private lemma toMatrix_Estar_superdiag_of_isSplitBasis (Φ : LeonardSys K V d)
    {w : Module.Basis (Fin (d + 1)) K V} (hw : Φ.IsSplitBasis w Φ.firstSplitSeq)
    (i : Fin (d + 1)) (m : Fin d) :
    LinearMap.toMatrix w w (Φ.Estar i) m.castSucc m.succ =
      if i = m.succ then Φ.firstSplitSeq m / (Φ.thetaStar i - Φ.thetaStar m.castSucc)
      else if i = m.castSucc then Φ.firstSplitSeq m / (Φ.thetaStar i - Φ.thetaStar m.succ)
      else 0 := by
  have hleft : (Matrix.splitUpperBidiag Φ.thetaStar Φ.firstSplitSeq *
      LinearMap.toMatrix w w (Φ.Estar i)) m.castSucc m.succ =
      Φ.thetaStar i * LinearMap.toMatrix w w (Φ.Estar i) m.castSucc m.succ := by
    have h := congr_fun (congr_fun (congrArg (LinearMap.toMatrix w w) (Φ.Astar_mul_Estar i))
      m.castSucc) m.succ
    rwa [LinearMap.toMatrix_mul, map_smul, hw.2, Matrix.smul_apply, smul_eq_mul] at h
  have hright : (LinearMap.toMatrix w w (Φ.Estar i) *
      Matrix.splitUpperBidiag Φ.thetaStar Φ.firstSplitSeq) m.castSucc m.succ =
      Φ.thetaStar i * LinearMap.toMatrix w w (Φ.Estar i) m.castSucc m.succ := by
    have h := congr_fun (congr_fun (congrArg (LinearMap.toMatrix w w) (Φ.Estar_mul_Astar i))
      m.castSucc) m.succ
    rwa [LinearMap.toMatrix_mul, map_smul, hw.2, Matrix.smul_apply, smul_eq_mul] at h
  rw [splitUpperBidiag_mul_superdiag, Φ.toMatrix_Estar_diag_of_isSplitBasis hw i m.succ] at hleft
  rw [mul_splitUpperBidiag_superdiag, Φ.toMatrix_Estar_diag_of_isSplitBasis hw i m.castSucc]
    at hright
  by_cases his : i = m.succ
  · subst his; simp only [↓reduceIte, mul_one] at hleft ⊢
    exact eq_div_of_mul_eq
      (sub_ne_zero.mpr (Φ.injective_thetaStar.ne (Fin.ne_of_val_ne (by simp [Fin.val_castSucc]))))
      (by linear_combination -hleft)
  · simp only [his, ↓reduceIte, mul_zero, add_zero] at hleft ⊢
    by_cases hic : i = m.castSucc
    · subst hic; simp only [↓reduceIte, one_mul] at hright ⊢
      exact eq_div_of_mul_eq
        (sub_ne_zero.mpr (Φ.injective_thetaStar.ne (Fin.ne_of_val_ne (by simp [Fin.val_castSucc]))))
        (by linear_combination -hright)
    · simp only [hic, ↓reduceIte]
      exact mul_left_cancel₀ (sub_ne_zero.mpr (Φ.injective_thetaStar.ne hic))
        (by linear_combination -hleft)
private lemma interA_eq_theta_add_sum_superdiag (Φ : LeonardSys K V d)
    {w : Module.Basis (Fin (d + 1)) K V} (hw : Φ.IsSplitBasis w Φ.firstSplitSeq)
    (i : Fin (d + 1)) :
    Φ.interA i = Φ.theta i + ∑ m : Fin d, LinearMap.toMatrix w w (Φ.Estar i) m.castSucc m.succ := by
  rw [interA_def, LinearMap.trace_eq_matrix_trace K w, LinearMap.toMatrix_mul, hw.1, Matrix.trace]
  simp_rw [Matrix.diag_apply, splitLowerBidiag_mul_diag, Finset.sum_add_distrib]
  have h1 : ∑ r : Fin (d + 1), Φ.theta r * LinearMap.toMatrix w w (Φ.Estar i) r r = Φ.theta i := by
    rw [Finset.sum_eq_single i]
    · rw [Φ.toMatrix_Estar_diag_of_isSplitBasis hw i i]; simp
    · intro r _ hri; rw [Φ.toMatrix_Estar_diag_of_isSplitBasis hw i r,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hri, mul_zero]
    · simp
  have h2 : (∑ r : Fin (d + 1),
        if hr : 0 < (r : ℕ) then LinearMap.toMatrix w w (Φ.Estar i) ⟨(r : ℕ) - 1, by omega⟩ r
        else 0) = ∑ m : Fin d, LinearMap.toMatrix w w (Φ.Estar i) m.castSucc m.succ := by
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs with hpos
    · exact congrArg (fun c ↦ LinearMap.toMatrix w w (Φ.Estar i) c m.succ)
        (Fin.ext (by simp [Fin.val_castSucc]))
    · exact absurd (Nat.succ_pos (m : ℕ)) hpos
  rw [h1, h2]
/-- Parameter-array formula for `Φ.interA 0` in terms of `Φ.firstSplitSeq` when `1 ≤ d`. -/
theorem interA_zero_eq_theta_add (Φ : LeonardSys K V d) (hd : 1 ≤ d) :
    Φ.interA 0 = Φ.theta 0 +
      Φ.firstSplitSeq ⟨0, hd⟩ / (Φ.thetaStar 0 - Φ.thetaStar ⟨1, by omega⟩) := by
  obtain ⟨w, hw⟩ := Φ.exists_isSplitBasis_firstSplitSeq
  rw [Φ.interA_eq_theta_add_sum_superdiag hw 0, Finset.sum_eq_single ⟨0, hd⟩]
  · rw [Φ.toMatrix_Estar_superdiag_of_isSplitBasis hw 0 ⟨0, hd⟩]
    have hne : (0 : Fin (d + 1)) ≠ (⟨0, hd⟩ : Fin d).succ := Fin.ne_of_val_ne (by simp)
    have heq : (0 : Fin (d + 1)) = (⟨0, hd⟩ : Fin d).castSucc := Fin.ext (by simp)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ite_eq_left_iff.mpr fun h ↦ absurd heq h,
      show (⟨0, hd⟩ : Fin d).succ = ⟨1, by omega⟩ from rfl]
  · intro m _ hm0; rw [Φ.toMatrix_Estar_superdiag_of_isSplitBasis hw 0 m]
    have hne1 : (0 : Fin (d + 1)) ≠ m.succ := Fin.ne_of_val_ne (by simp)
    have hne2 : (0 : Fin (d + 1)) ≠ m.castSucc := fun h ↦
      hm0 (Fin.ext (by simpa [Fin.val_castSucc] using congrArg Fin.val h.symm))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1, ite_eq_right_iff.mpr fun h ↦ absurd h hne2]
  · simp
/-- Parameter-array formula for `Φ.interA i` (`0 < i < d`) in terms of `Φ.firstSplitSeq`. -/
theorem interA_eq_theta_add (Φ : LeonardSys K V d) {i : Fin (d + 1)}
    (hi0 : 0 < (i : ℕ)) (hid : (i : ℕ) < d) :
    Φ.interA i = Φ.theta i +
      Φ.firstSplitSeq ⟨(i : ℕ) - 1, by omega⟩ /
        (Φ.thetaStar i - Φ.thetaStar ⟨(i : ℕ) - 1, by omega⟩) +
      Φ.firstSplitSeq ⟨(i : ℕ), hid⟩ /
        (Φ.thetaStar i - Φ.thetaStar ⟨(i : ℕ) + 1, by omega⟩) := by
  obtain ⟨w, hw⟩ := Φ.exists_isSplitBasis_firstSplitSeq
  let m₁ : Fin d := ⟨(i : ℕ) - 1, by omega⟩; let m₂ : Fin d := ⟨(i : ℕ), hid⟩
  have hm₂₁ : m₂ ≠ m₁ := Fin.ne_of_val_ne (by dsimp [m₁, m₂]; omega)
  rw [Φ.interA_eq_theta_add_sum_superdiag hw i, ← Finset.add_sum_erase _ _ (Finset.mem_univ m₁),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hm₂₁, Finset.mem_univ m₂⟩)]
  have hrest : ∑ m ∈ (Finset.univ.erase m₁).erase m₂,
      LinearMap.toMatrix w w (Φ.Estar i) m.castSucc m.succ = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      rcases Finset.mem_erase.mp hm with ⟨hm2, hm1'⟩
      rw [Φ.toMatrix_Estar_superdiag_of_isSplitBasis hw i m]
      have hne1 : i ≠ m.succ := fun h ↦ (Finset.mem_erase.mp hm1').1
        (Fin.ext (by have := congrArg Fin.val h; simp [m₁] at this ⊢; omega))
      have hne2 : i ≠ m.castSucc := fun h ↦ hm2
        (Fin.ext (by have := congrArg Fin.val h; simp [m₂] at this ⊢; omega))
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1, ite_eq_right_iff.mpr fun h ↦ absurd h hne2]
  have hv₁ : LinearMap.toMatrix w w (Φ.Estar i) m₁.castSucc m₁.succ =
      Φ.firstSplitSeq m₁ / (Φ.thetaStar i - Φ.thetaStar ⟨(i : ℕ) - 1, by omega⟩) := by
    rw [Φ.toMatrix_Estar_superdiag_of_isSplitBasis hw i m₁]
    have hs : i = m₁.succ := Fin.ext (by simp [m₁]; omega)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h,
      show m₁.castSucc = ⟨(i : ℕ) - 1, by omega⟩ from rfl]
  have hv₂ : LinearMap.toMatrix w w (Φ.Estar i) m₂.castSucc m₂.succ =
      Φ.firstSplitSeq m₂ / (Φ.thetaStar i - Φ.thetaStar ⟨(i : ℕ) + 1, by omega⟩) := by
    rw [Φ.toMatrix_Estar_superdiag_of_isSplitBasis hw i m₂]
    have hns : i ≠ m₂.succ := Fin.ne_of_val_ne (by simp [m₂])
    have hc : i = m₂.castSucc := Fin.ext rfl
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hns, ite_eq_left_iff.mpr fun h ↦ absurd hc h,
      show m₂.succ = ⟨(i : ℕ) + 1, by omega⟩ from rfl]
  rw [hrest, add_zero, hv₁, hv₂, add_assoc]
/-- Parameter-array formula for `Φ.interA ⟨d, _⟩` in terms of `Φ.firstSplitSeq` when `1 ≤ d`. -/
theorem interA_last_eq_theta_add (Φ : LeonardSys K V d) (hd : 1 ≤ d) :
    Φ.interA ⟨d, Nat.lt_succ_self d⟩ = Φ.theta ⟨d, Nat.lt_succ_self d⟩ +
      Φ.firstSplitSeq ⟨d - 1, by omega⟩ /
        (Φ.thetaStar ⟨d, Nat.lt_succ_self d⟩ - Φ.thetaStar ⟨d - 1, by omega⟩) := by
  obtain ⟨w, hw⟩ := Φ.exists_isSplitBasis_firstSplitSeq
  let m₀ : Fin d := ⟨d - 1, by omega⟩; let ilast : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
  rw [Φ.interA_eq_theta_add_sum_superdiag hw ilast, Finset.sum_eq_single m₀]
  · rw [Φ.toMatrix_Estar_superdiag_of_isSplitBasis hw ilast m₀]
    have hs : ilast = m₀.succ := Fin.ext (by simp [ilast, m₀]; omega)
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h, show m₀.castSucc = ⟨d - 1, by omega⟩ from rfl]
  · intro m _ hm; rw [Φ.toMatrix_Estar_superdiag_of_isSplitBasis hw ilast m]
    have hne1 : ilast ≠ m.succ := fun h ↦ hm (Fin.ext (by
      have := congrArg Fin.val h; simp [ilast, m₀] at this ⊢; omega))
    have hne2 : ilast ≠ m.castSucc := Fin.ne_of_val_ne (by dsimp [ilast]; exact ne_of_gt m.isLt)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1, ite_eq_right_iff.mpr fun h ↦ absurd h hne2]
  · simp
/-- Parameter-array formula for `Φ.interA 0` in terms of `Φ.secondSplitSeq` when `1 ≤ d`. -/
theorem interA_zero_eq_theta_last_add (Φ : LeonardSys K V d) (hd : 1 ≤ d) :
    Φ.interA 0 = Φ.theta ⟨d, Nat.lt_succ_self d⟩ +
      Φ.secondSplitSeq ⟨0, hd⟩ / (Φ.thetaStar 0 - Φ.thetaStar ⟨1, by omega⟩) := by
  simpa [show Fin.rev (0 : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ from Fin.ext (by simp)] using
    Φ.ddown.interA_zero_eq_theta_add hd
/-- Parameter-array formula for `Φ.interA i` (`0 < i < d`) in terms of `Φ.secondSplitSeq`. -/
theorem interA_eq_theta_rev_add (Φ : LeonardSys K V d) {i : Fin (d + 1)}
    (hi0 : 0 < (i : ℕ)) (hid : (i : ℕ) < d) :
    Φ.interA i = Φ.theta (Fin.rev i) +
      Φ.secondSplitSeq ⟨(i : ℕ) - 1, by omega⟩ /
        (Φ.thetaStar i - Φ.thetaStar ⟨(i : ℕ) - 1, by omega⟩) +
      Φ.secondSplitSeq ⟨(i : ℕ), hid⟩ /
        (Φ.thetaStar i - Φ.thetaStar ⟨(i : ℕ) + 1, by omega⟩) := by
  simpa using Φ.ddown.interA_eq_theta_add hi0 hid
/-- Parameter-array formula for `Φ.interA ⟨d, _⟩` in terms of `Φ.secondSplitSeq` when `1 ≤ d`. -/
theorem interA_last_eq_theta_zero_add (Φ : LeonardSys K V d) (hd : 1 ≤ d) :
    Φ.interA ⟨d, Nat.lt_succ_self d⟩ = Φ.theta 0 +
      Φ.secondSplitSeq ⟨d - 1, by omega⟩ /
        (Φ.thetaStar ⟨d, Nat.lt_succ_self d⟩ - Φ.thetaStar ⟨d - 1, by omega⟩) := by
  simpa [show Fin.rev (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = 0 from Fin.ext (by simp)] using
    Φ.ddown.interA_last_eq_theta_add hd
/-- Telescoping difference identity for `Φ.firstSplitSeq i - Φ.secondSplitSeq i`. -/
theorem firstSplitSeq_sub_secondSplitSeq (Φ : LeonardSys K V d) (i : Fin d) :
    Φ.firstSplitSeq i - Φ.secondSplitSeq i =
      (Φ.thetaStar i.succ - Φ.thetaStar i.castSucc) *
        ∑ l ∈ Finset.univ.filter (fun l : Fin (d + 1) ↦ (l : ℕ) ≤ (i : ℕ)),
          (Φ.theta l - Φ.theta (Fin.rev l)) := by
  have hdiv : ∀ n : ℕ, (hn : n < d) →
      (Φ.firstSplitSeq ⟨n, hn⟩ - Φ.secondSplitSeq ⟨n, hn⟩) /
        (Φ.thetaStar (⟨n, hn⟩ : Fin d).succ - Φ.thetaStar (⟨n, hn⟩ : Fin d).castSucc) =
      ∑ l ∈ Finset.univ.filter (fun l : Fin (d + 1) ↦ (l : ℕ) ≤ n),
        (Φ.theta l - Φ.theta (Fin.rev l)) := by
    intro n; induction n with
    | zero =>
      intro hn; have h0 := (Φ.interA_zero_eq_theta_add (by omega)).symm.trans
        (Φ.interA_zero_eq_theta_last_add (by omega))
      have hset : Finset.univ.filter (fun l : Fin (d + 1) ↦ (l : ℕ) ≤ 0) = {0} := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ Fin.ext (Nat.eq_zero_of_le_zero h), fun h ↦ by subst h; simp⟩
      have hsub : Φ.thetaStar ⟨1, by omega⟩ - Φ.thetaStar 0 ≠ 0 :=
        sub_ne_zero.mpr (Φ.injective_thetaStar.ne (Fin.ne_of_val_ne (by simp)))
      have hsub' : Φ.thetaStar 0 - Φ.thetaStar ⟨1, by omega⟩ ≠ 0 :=
        sub_ne_zero.mpr (Φ.injective_thetaStar.ne (Fin.ne_of_val_ne (by simp)))
      rw [hset, Finset.sum_singleton,
        show Fin.rev (0 : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ from Fin.ext (by simp),
        show (⟨0, hn⟩ : Fin d).succ = ⟨1, by omega⟩ from rfl,
        show (⟨0, hn⟩ : Fin d).castSucc = 0 from rfl, div_eq_iff hsub]
      have hmul := congrArg (· * (Φ.thetaStar 0 - Φ.thetaStar ⟨1, by omega⟩)) h0
      simp only [add_mul, div_mul_cancel₀ _ hsub'] at hmul; linear_combination hmul
    | succ n ih =>
      intro hn; have hn0 : n < d := Nat.lt_of_succ_lt hn
      let l₀ : Fin (d + 1) := ⟨n + 1, by omega⟩
      have hl0_pos : 0 < (l₀ : ℕ) := by dsimp [l₀]; omega
      have hl0_lt : (l₀ : ℕ) < d := by dsimp [l₀]; omega
      have heq := (Φ.interA_eq_theta_add hl0_pos hl0_lt).symm.trans
        (Φ.interA_eq_theta_rev_add hl0_pos hl0_lt)
      have hset : Finset.univ.filter (fun l : Fin (d + 1) ↦ (l : ℕ) ≤ n + 1) =
          insert l₀ (Finset.univ.filter (fun l : Fin (d + 1) ↦ (l : ℕ) ≤ n)) := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun hl ↦ (Nat.le_iff_lt_or_eq.mp hl).elim (fun _ ↦ Or.inr (by omega))
          (fun h ↦ Or.inl (Fin.ext h)),
          fun h ↦ h.elim (fun hl ↦ by subst hl; exact le_rfl) (fun _ ↦ by omega)⟩
      rw [hset, Finset.sum_insert (by simp [l₀]), ← ih hn0]
      have hden : Φ.thetaStar l₀ - Φ.thetaStar ⟨(l₀ : ℕ) + 1, by omega⟩ =
          -(Φ.thetaStar ⟨(l₀ : ℕ) + 1, by omega⟩ - Φ.thetaStar l₀) := by ring
      rw [show (⟨(l₀ : ℕ) - 1, by omega⟩ : Fin d) = ⟨n, hn0⟩ from rfl,
        show (⟨(l₀ : ℕ), hl0_lt⟩ : Fin d) = ⟨n + 1, hn⟩ from rfl, hden, div_neg, div_neg] at heq
      rw [show (⟨n, hn0⟩ : Fin d).succ = l₀ from rfl,
        show (⟨n, hn0⟩ : Fin d).castSucc = ⟨(l₀ : ℕ) - 1, by omega⟩ from rfl,
        show (⟨n + 1, hn⟩ : Fin d).succ = ⟨(l₀ : ℕ) + 1, by omega⟩ from rfl,
        show (⟨n + 1, hn⟩ : Fin d).castSucc = l₀ from rfl]
      linear_combination -heq
  have hsub : Φ.thetaStar i.succ - Φ.thetaStar i.castSucc ≠ 0 :=
    sub_ne_zero.mpr (Φ.injective_thetaStar.ne (Fin.ne_of_val_ne (by simp [Fin.val_castSucc])))
  have hi := hdiv i.val i.isLt; rwa [div_eq_iff hsub, mul_comm] at hi
/-- Dual telescoping difference identity for `Φ.firstSplitSeq i - Φ.secondSplitSeq (Fin.rev i)`. -/
theorem firstSplitSeq_sub_secondSplitSeq_rev (Φ : LeonardSys K V d) (i : Fin d) :
    Φ.firstSplitSeq i - Φ.secondSplitSeq (Fin.rev i) =
      (Φ.theta i.succ - Φ.theta i.castSucc) *
        ∑ l ∈ Finset.univ.filter (fun l : Fin (d + 1) ↦ (l : ℕ) ≤ (i : ℕ)),
          (Φ.thetaStar l - Φ.thetaStar (Fin.rev l)) := by
  simpa using Φ.dual.firstSplitSeq_sub_secondSplitSeq i
/-- Boundary formula expressing `Φ.firstSplitSeq 0` via `Φ.interA 0`. -/
theorem firstSplitSeq_zero_eq_interA (Φ : LeonardSys K V d) (hd : 1 ≤ d) :
    Φ.firstSplitSeq ⟨0, hd⟩ =
      (Φ.interA 0 - Φ.theta 0) * (Φ.thetaStar 0 - Φ.thetaStar ⟨1, by omega⟩) := by
  rw [Φ.interA_zero_eq_theta_add hd, add_sub_cancel_left, div_mul_cancel₀ _
    (sub_ne_zero.mpr (Φ.injective_thetaStar.ne (Fin.ne_of_val_ne (by simp))))]
/-- Boundary formula expressing `Φ.secondSplitSeq 0` via `Φ.interA 0`. -/
theorem secondSplitSeq_zero_eq_interA (Φ : LeonardSys K V d) (hd : 1 ≤ d) :
    Φ.secondSplitSeq ⟨0, hd⟩ =
      (Φ.interA 0 - Φ.theta ⟨d, Nat.lt_succ_self d⟩) *
        (Φ.thetaStar 0 - Φ.thetaStar ⟨1, by omega⟩) := by
  rw [Φ.interA_zero_eq_theta_last_add hd, add_sub_cancel_left, div_mul_cancel₀ _
    (sub_ne_zero.mpr (Φ.injective_thetaStar.ne (Fin.ne_of_val_ne (by simp))))]
/-- Boundary formula expressing `Φ.firstSplitSeq ⟨d - 1, _⟩` via `Φ.interA ⟨d, _⟩`. -/
theorem firstSplitSeq_last_eq_interA (Φ : LeonardSys K V d) (hd : 1 ≤ d) :
    Φ.firstSplitSeq ⟨d - 1, by omega⟩ =
      (Φ.interA ⟨d, Nat.lt_succ_self d⟩ - Φ.theta ⟨d, Nat.lt_succ_self d⟩) *
        (Φ.thetaStar ⟨d, Nat.lt_succ_self d⟩ - Φ.thetaStar ⟨d - 1, by omega⟩) := by
  rw [Φ.interA_last_eq_theta_add hd, add_sub_cancel_left, div_mul_cancel₀ _
    (sub_ne_zero.mpr (Φ.injective_thetaStar.ne (Fin.ne_of_val_ne (by dsimp; omega))))]
/-- Boundary formula expressing `Φ.secondSplitSeq ⟨d - 1, _⟩` via `Φ.interA ⟨d, _⟩`. -/
theorem secondSplitSeq_last_eq_interA (Φ : LeonardSys K V d) (hd : 1 ≤ d) :
    Φ.secondSplitSeq ⟨d - 1, by omega⟩ =
      (Φ.interA ⟨d, Nat.lt_succ_self d⟩ - Φ.theta 0) *
        (Φ.thetaStar ⟨d, Nat.lt_succ_self d⟩ - Φ.thetaStar ⟨d - 1, by omega⟩) := by
  rw [Φ.interA_last_eq_theta_zero_add hd, add_sub_cancel_left, div_mul_cancel₀ _
    (sub_ne_zero.mpr (Φ.injective_thetaStar.ne (Fin.ne_of_val_ne (by dsimp; omega))))]
private lemma sum_filter_le_pred_sub_rev (f : Fin (d + 1) → K) (hd : 1 ≤ d) :
    ∑ l ∈ Finset.univ.filter (fun l : Fin (d + 1) ↦ (l : ℕ) ≤ d - 1), (f l - f (Fin.rev l)) =
      f 0 - f ⟨d, Nat.lt_succ_self d⟩ := by
  let ilast : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
  have hpart : (Finset.univ : Finset (Fin (d + 1))) =
      insert ilast (Finset.univ.filter (fun l : Fin (d + 1) ↦ (l : ℕ) ≤ d - 1)) := by
    ext l; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    by_cases hl : (l : ℕ) = d; exacts [Or.inl (Fin.ext hl), Or.inr (by have := l.isLt; omega)]
  have htot : ∑ l : Fin (d + 1), (f l - f (Fin.rev l)) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]; exact (Equiv.sum_comp Fin.revPerm f).symm
  rw [hpart, Finset.sum_insert (by simp [ilast]; omega)] at htot
  rw [show Fin.rev ilast = 0 from Fin.ext (by simp [ilast])] at htot; linear_combination htot
/-- Formula for `Φ.firstSplitSeq ⟨d - 1, _⟩` via `Φ.interA 0`, `Φ.theta`, and `Φ.thetaStar`. -/
theorem firstSplitSeq_last_eq_of_interA_zero (Φ : LeonardSys K V d) (hd : 1 ≤ d) :
    Φ.firstSplitSeq ⟨d - 1, by omega⟩ =
      (Φ.interA 0 - Φ.theta ⟨d, Nat.lt_succ_self d⟩) *
        (Φ.thetaStar 0 - Φ.thetaStar ⟨1, by omega⟩) +
      (Φ.thetaStar ⟨d, Nat.lt_succ_self d⟩ - Φ.thetaStar 0) *
        (Φ.theta ⟨d - 1, by omega⟩ - Φ.theta ⟨d, Nat.lt_succ_self d⟩) := by
  let m : Fin d := ⟨d - 1, by omega⟩; have hdiff := Φ.firstSplitSeq_sub_secondSplitSeq_rev m
  rw [show Fin.rev m = ⟨0, hd⟩ from Fin.ext (by simp [m]; omega),
    show m.succ = ⟨d, Nat.lt_succ_self d⟩ from Fin.ext (by simp [m]; omega),
    show m.castSucc = ⟨d - 1, by omega⟩ from rfl, show (m : ℕ) = d - 1 from rfl,
    sum_filter_le_pred_sub_rev Φ.thetaStar hd, Φ.secondSplitSeq_zero_eq_interA hd] at hdiff
  linear_combination hdiff
/-- Formula for `Φ.secondSplitSeq ⟨d - 1, _⟩` via `Φ.interA 0`, `Φ.theta`, and `Φ.thetaStar`. -/
theorem secondSplitSeq_last_eq_of_interA_zero (Φ : LeonardSys K V d) (hd : 1 ≤ d) :
    Φ.secondSplitSeq ⟨d - 1, by omega⟩ =
      (Φ.interA 0 - Φ.theta 0) * (Φ.thetaStar 0 - Φ.thetaStar ⟨1, by omega⟩) +
      (Φ.thetaStar ⟨d, Nat.lt_succ_self d⟩ - Φ.thetaStar 0) *
        (Φ.theta ⟨1, by omega⟩ - Φ.theta 0) := by
  let m : Fin d := ⟨0, hd⟩; have hdiff := Φ.firstSplitSeq_sub_secondSplitSeq_rev m
  have hset : Finset.univ.filter (fun l : Fin (d + 1) ↦ (l : ℕ) ≤ (m : ℕ)) = {0} := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h ↦ Fin.ext (Nat.eq_zero_of_le_zero h), fun h ↦ by subst h; simp [m]⟩
  rw [show Fin.rev m = ⟨d - 1, by omega⟩ from Fin.ext (by simp [m]),
    show m.succ = ⟨1, by omega⟩ from rfl, show m.castSucc = 0 from rfl, hset,
    Finset.sum_singleton, show Fin.rev (0 : Fin (d + 1)) = ⟨d, Nat.lt_succ_self d⟩ from
      Fin.ext (by simp), Φ.firstSplitSeq_zero_eq_interA hd] at hdiff
  linear_combination -hdiff
/-- Formula expressing `Φ.interA ⟨d, _⟩` in terms of `Φ.interA 0`, `Φ.theta`, and `Φ.thetaStar`. -/
theorem interA_last_eq_of_interA_zero (Φ : LeonardSys K V d) (hd : 1 ≤ d) :
    Φ.interA ⟨d, Nat.lt_succ_self d⟩ =
      (Φ.interA 0 * (Φ.thetaStar 0 - Φ.thetaStar ⟨1, by omega⟩) +
        Φ.theta ⟨d, Nat.lt_succ_self d⟩ *
          (Φ.thetaStar ⟨1, by omega⟩ - Φ.thetaStar ⟨d - 1, by omega⟩) +
        Φ.theta ⟨d - 1, by omega⟩ *
          (Φ.thetaStar ⟨d, Nat.lt_succ_self d⟩ - Φ.thetaStar 0)) /
      (Φ.thetaStar ⟨d, Nat.lt_succ_self d⟩ - Φ.thetaStar ⟨d - 1, by omega⟩) := by
  have hsub : Φ.thetaStar ⟨d, Nat.lt_succ_self d⟩ - Φ.thetaStar ⟨d - 1, by omega⟩ ≠ 0 :=
    sub_ne_zero.mpr (Φ.injective_thetaStar.ne (Fin.ne_of_val_ne (by dsimp; omega)))
  rw [Φ.interA_last_eq_theta_add hd, Φ.firstSplitSeq_last_eq_of_interA_zero hd, eq_div_iff hsub]
  have hdiv := div_mul_cancel₀
    ((Φ.interA 0 - Φ.theta ⟨d, Nat.lt_succ_self d⟩) *
      (Φ.thetaStar 0 - Φ.thetaStar ⟨1, by omega⟩) +
      (Φ.thetaStar ⟨d, Nat.lt_succ_self d⟩ - Φ.thetaStar 0) *
      (Φ.theta ⟨d - 1, by omega⟩ - Φ.theta ⟨d, Nat.lt_succ_self d⟩)) hsub
  linear_combination hdiv
/-- Diameter-2 formula for `Φ.interA 2` in terms of `Φ.interA 0`, `Φ.theta`, `Φ.thetaStar`. -/
theorem interA_two_of_two (Φ : LeonardSys K V 2) :
    Φ.interA 2 =
      (Φ.interA 0 * (Φ.thetaStar 0 - Φ.thetaStar 1) +
        Φ.theta 1 * (Φ.thetaStar 2 - Φ.thetaStar 0)) / (Φ.thetaStar 2 - Φ.thetaStar 1) := by
  have h := Φ.interA_last_eq_of_interA_zero (by decide)
  change Φ.interA 2 =
    (Φ.interA 0 * (Φ.thetaStar 0 - Φ.thetaStar 1) + Φ.theta 2 * (Φ.thetaStar 1 - Φ.thetaStar 1) +
      Φ.theta 1 * (Φ.thetaStar 2 - Φ.thetaStar 0)) / (Φ.thetaStar 2 - Φ.thetaStar 1) at h
  rw [h]; congr 1; ring
/-- Diameter-2 formula for `Φ.interA 1` in terms of `Φ.interA 0`, `Φ.theta`, `Φ.thetaStar`. -/
theorem interA_one_of_two (Φ : LeonardSys K V 2) :
    Φ.interA 1 = Φ.theta 0 + Φ.theta 2 +
      (Φ.theta 1 * (Φ.thetaStar 0 - Φ.thetaStar 1) -
        Φ.interA 0 * (Φ.thetaStar 0 - 2 * Φ.thetaStar 1 + Φ.thetaStar 2)) /
      (Φ.thetaStar 2 - Φ.thetaStar 1) := by
  have hsum := Φ.sum_interA_eq_sum_theta; rw [Fin.sum_univ_three, Fin.sum_univ_three] at hsum
  have hsub : Φ.thetaStar 2 - Φ.thetaStar 1 ≠ 0 :=
    sub_ne_zero.mpr (Φ.injective_thetaStar.ne (by decide))
  have ha1 : Φ.interA 1 = Φ.theta 0 + Φ.theta 1 + Φ.theta 2 - Φ.interA 0 - Φ.interA 2 := by
    linear_combination hsum
  rw [ha1, Φ.interA_two_of_two]; field_simp [hsub]; ring
end InterAParamFormulas

section DualProjBasisAndInterBC
variable {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup V'] [Module K V'] {d : ℕ}
/-- For nonzero `u ∈ E_0 V`, every dual projection `Φ.Estar i u` is nonzero. -/
theorem Estar_apply_ne_zero_of_mem_range_E_zero (Φ : LeonardSys K V d) {u : V}
    (hu_mem : u ∈ LinearMap.range (Φ.E 0)) (hu_ne : u ≠ 0) (i : Fin (d + 1)) :
    Φ.Estar i u ≠ 0 := by
  let b := adaptedBasisAtZero Φ.isStandardOrdering_E.1 hu_mem hu_ne
  have hMstar := (Φ.isStandardOrdering_E.isLeonardBasis_of_mem_range
    (adaptedBasisAtZero_mem_range Φ.isStandardOrdering_E.1 hu_mem hu_ne)).2
  let c : K := ∏ j ∈ Finset.univ.erase i, (Φ.thetaStar i - Φ.thetaStar j)⁻¹
  let q : K[X] := ∏ j ∈ Finset.univ.erase i, (X - C (Φ.thetaStar j))
  have hc_ne : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j hj ↦
    inv_ne_zero (sub_ne_zero.mpr (Φ.injective_thetaStar.ne (Finset.ne_of_mem_erase hj).symm))
  have hlag : lagrangePoly Φ.thetaStar i = C c * q := by
    rw [lagrangePoly_def, Finset.prod_mul_distrib, map_prod]
  have hq_monic : q.Monic := monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hq_deg : q.natDegree = d := by
    rw [natDegree_prod _ _ fun _ _ ↦ (monic_X_sub_C _).ne_zero]
    have h1 : ∑ j ∈ Finset.univ.erase i, (X - C (Φ.thetaStar j)).natDegree =
        (Finset.univ.erase i).card := by simp
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]; omega
  have hq_sum : q = ∑ r ∈ Finset.range (d + 1), monomial r (q.coeff r) :=
    as_sum_range' q (d + 1) (by omega)
  have hq_lead : q.coeff d = 1 := by rw [← hq_deg]; exact hq_monic.leadingCoeff
  have hrepr : b.repr ((Polynomial.aeval Φ.Astar q) (b 0)) (Fin.last d) ≠ 0 := by
    conv_lhs => rw [hq_sum, map_sum, LinearMap.sum_apply, repr_sum_fin]
    have hterm : ∀ r : ℕ, b.repr ((Polynomial.aeval Φ.Astar (monomial r (q.coeff r))) (b 0))
        (Fin.last d) = q.coeff r * ((LinearMap.toMatrix b b Φ.Astar) ^ r) (Fin.last d) 0 := by
      intro r
      have hpow : b.repr ((Φ.Astar ^ r) (b 0)) (Fin.last d) =
          ((LinearMap.toMatrix b b Φ.Astar) ^ r) (Fin.last d) 0 := by
        rw [← LinearMap.toMatrix_apply, LinearMap.toMatrix_pow]
      simp [aeval_monomial, ← Algebra.smul_def, hpow]
    simp_rw [hterm]; rw [Finset.sum_eq_single d]
    · rw [hq_lead, one_mul]; exact hMstar.pow_apply_ne_zero_of_eq (by simp)
    · intro r hr hrd; have hr_lt : r < d := by have := Finset.mem_range.mp hr; omega
      rw [hMstar.isTridiagonal.pow_apply_eq_zero_of_lt (by simp [hr_lt]), mul_zero]
    · simp
  intro h0
  rw [Φ.Estar_eq_primitiveIdempotent i, primitiveIdempotent_def, hlag, map_mul, aeval_C,
    end_mul_apply, algebraMap_end_apply] at h0
  have hq0 : (Polynomial.aeval Φ.Astar q) (b 0) = 0 := by
    rw [adaptedBasisAtZero_zero]; exact (smul_eq_zero.mp h0).resolve_left hc_ne
  exact hrepr (by rw [hq0, map_zero, zero_apply])

/-- Canonical `Estar`-adapted *dual-projection basis* `i ↦ Φ.Estar i u` (`0 ≠ u ∈ E_0 V`). -/
noncomputable def dualProjBasis (Φ : LeonardSys K V d) {u : V}
    (hu_mem : u ∈ LinearMap.range (Φ.E 0)) (hu_ne : u ≠ 0) : Module.Basis (Fin (d + 1)) K V :=
  Φ.isStandardOrdering_Estar.1.basisOfMemRange (fun i ↦ Φ.Estar i u) (fun _ ↦ ⟨u, rfl⟩)
    (Φ.Estar_apply_ne_zero_of_mem_range_E_zero hu_mem hu_ne)
@[simp, grind =] lemma dualProjBasis_apply (Φ : LeonardSys K V d) {u : V}
    (hu_mem : u ∈ LinearMap.range (Φ.E 0)) (hu_ne : u ≠ 0) (i : Fin (d + 1)) :
    Φ.dualProjBasis hu_mem hu_ne i = Φ.Estar i u :=
  IsPrimIdempotentOrdering.basisOfMemRange_apply _ _ _ _ i
/-- Every vector `Φ.dualProjBasis hu_mem hu_ne i` lies in `LinearMap.range (Φ.Estar i)`. -/
theorem dualProjBasis_mem_range_Estar (Φ : LeonardSys K V d) {u : V}
    (hu_mem : u ∈ LinearMap.range (Φ.E 0)) (hu_ne : u ≠ 0) (i : Fin (d + 1)) :
    Φ.dualProjBasis hu_mem hu_ne i ∈ LinearMap.range (Φ.Estar i) := by
  rw [dualProjBasis_apply]; exact ⟨u, rfl⟩
/-- The dual-projection basis sums to the seed vector `u`. -/
@[grind =] theorem sum_dualProjBasis (Φ : LeonardSys K V d) {u : V}
    (hu_mem : u ∈ LinearMap.range (Φ.E 0)) (hu_ne : u ≠ 0) :
    ∑ i : Fin (d + 1), Φ.dualProjBasis hu_mem hu_ne i = u := by
  simp_rw [dualProjBasis_apply, ← LinearMap.sum_apply, Φ.sum_Estar, end_one_apply]
/-- `Φ.dualProjBasis hu_mem hu_ne` is a Leonard basis for `(Φ.Astar, Φ.A)`. -/
theorem isLeonardBasis_dualProjBasis (Φ : LeonardSys K V d) {u : V}
    (hu_mem : u ∈ LinearMap.range (Φ.E 0)) (hu_ne : u ≠ 0) :
    IsLeonardBasis Φ.Astar Φ.A (Φ.dualProjBasis hu_mem hu_ne) :=
  Φ.isStandardOrdering_Estar.isLeonardBasis_of_mem_range
    (Φ.dualProjBasis_mem_range_Estar hu_mem hu_ne)
@[simp, grind =] theorem toMatrix_Astar_dualProjBasis (Φ : LeonardSys K V d) {u : V}
    (hu_mem : u ∈ LinearMap.range (Φ.E 0)) (hu_ne : u ≠ 0) :
    LinearMap.toMatrix (Φ.dualProjBasis hu_mem hu_ne) (Φ.dualProjBasis hu_mem hu_ne) Φ.Astar =
      Matrix.diagonal Φ.thetaStar :=
  Φ.isStandardOrdering_Estar.1.toMatrix_eq_diagonal (Φ.dualProjBasis_mem_range_Estar hu_mem hu_ne)
private lemma row_sum_toMatrix_A_dualProjBasis (Φ : LeonardSys K V d) {u : V}
    (hu_mem : u ∈ LinearMap.range (Φ.E 0)) (hu_ne : u ≠ 0) (i : Fin (d + 1)) :
    ∑ j : Fin (d + 1), LinearMap.toMatrix (Φ.dualProjBasis hu_mem hu_ne)
        (Φ.dualProjBasis hu_mem hu_ne) Φ.A i j = Φ.theta 0 := by
  let y := Φ.dualProjBasis hu_mem hu_ne
  have hAu : Φ.A u = Φ.theta 0 • u := by
    rcases hu_mem with ⟨w, rfl⟩
    change (Φ.A * Φ.E 0) w = Φ.theta 0 • (Φ.E 0 w); rw [Φ.A_mul_E 0, LinearMap.smul_apply]
  have h1 : y.repr (Φ.A (∑ j : Fin (d + 1), y j)) i =
      ∑ j : Fin (d + 1), LinearMap.toMatrix y y Φ.A i j := by
    rw [map_sum, repr_sum_fin]
    exact Finset.sum_congr rfl fun j _ ↦ (LinearMap.toMatrix_apply y y Φ.A i j).symm
  have hsum_y : ∑ j : Fin (d + 1), y j = u := Φ.sum_dualProjBasis hu_mem hu_ne
  have h2 : y.repr (Φ.A (∑ j : Fin (d + 1), y j)) i = Φ.theta 0 := by
    rw [hsum_y, hAu, ← hsum_y, map_smul, smul_apply, smul_eq_mul, repr_sum_fin,
      Finset.sum_eq_single i]
    · simp
    · intro j _ hji; rw [y.repr_self, Finsupp.single_eq_of_ne hji.symm]
    · simp
  exact h1.symm.trans h2

/-- Nonvanishing trace identity `LinearMap.trace K V (Φ.Estar i * Φ.E 0) ≠ 0` (`0 ≤ i ≤ d`). -/
theorem trace_Estar_mul_E_zero_ne_zero (Φ : LeonardSys K V d) (i : Fin (d + 1)) :
    LinearMap.trace K V (Φ.Estar i * Φ.E 0) ≠ 0 := by
  rcases Φ.isStandardOrdering_E.1.exists_mem_range_ne_zero 0 with ⟨u, hu_mem, hu_ne⟩
  let y := Φ.dualProjBasis hu_mem hu_ne
  have hM : (LinearMap.toMatrix y y Φ.A).IsIrredTridiagonal :=
    (Φ.isLeonardBasis_dualProjBasis hu_mem hu_ne).2
  let lam : Fin (d + 1) → K := fun k ↦ LinearMap.trace K V (Φ.Estar k * Φ.E 0)
  have hu0 : Φ.E 0 u = u := Φ.isStandardOrdering_E.1.apply_of_mem_range hu_mem
  have hEy : ∀ k : Fin (d + 1), Φ.E 0 (y k) = lam k • u := fun k ↦ by
    calc Φ.E 0 (y k) = (Φ.E 0 * Φ.Estar k * Φ.E 0) u := by
          rw [end_mul_apply, end_mul_apply, hu0]
          exact congrArg (Φ.E 0) (Φ.dualProjBasis_apply hu_mem hu_ne k)
      _ = lam k • u := by
          rw [sandwich_self_eq_trace_smul Φ.isStandardOrdering_E.1 (Φ.Estar k) 0,
            LinearMap.smul_apply, hu0]
  have hbal : ∀ j : Fin (d + 1),
      ∑ m : Fin (d + 1), (LinearMap.toMatrix y y Φ.A)ᵀ j m * lam m =
        ∑ m : Fin (d + 1), LinearMap.toMatrix y y Φ.A j m * lam j := fun j ↦ by
    have hAy : Φ.A (y j) = ∑ m : Fin (d + 1), LinearMap.toMatrix y y Φ.A m j • y m := by
      conv_lhs => rw [← y.sum_repr (Φ.A (y j))]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [← LinearMap.toMatrix_apply]
    have hlhs : Φ.E 0 (Φ.A (y j)) = (Φ.theta 0 * lam j) • u := by
      change (Φ.E 0 * Φ.A) (y j) = _; rw [Φ.E_mul_A 0, LinearMap.smul_apply, hEy j, smul_smul]
    have hrhs : Φ.E 0 (Φ.A (y j)) =
        (∑ m : Fin (d + 1), LinearMap.toMatrix y y Φ.A m j * lam m) • u := by
      rw [hAy, map_sum, Finset.sum_smul]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [map_smul, hEy m, smul_smul]
    have heq : ∑ m : Fin (d + 1), LinearMap.toMatrix y y Φ.A m j * lam m = Φ.theta 0 * lam j :=
      smul_left_injective K hu_ne (hrhs.symm.trans hlhs)
    rw [← Φ.row_sum_toMatrix_A_dualProjBasis hu_mem hu_ne j, Finset.sum_mul] at heq
    simpa [Matrix.transpose_apply] using heq
  have hstep : ∀ n : ℕ, (hn : n < d) →
      LinearMap.toMatrix y y Φ.A ⟨n + 1, by omega⟩ ⟨n, by omega⟩ * lam ⟨n + 1, by omega⟩ =
        LinearMap.toMatrix y y Φ.A ⟨n, by omega⟩ ⟨n + 1, by omega⟩ * lam ⟨n, by omega⟩ := by
    intro n; induction n with
    | zero =>
      intro hn; have h0 := hbal 0
      rw [isTridiagonal_row_sum_mul hM.transpose.isTridiagonal,
        isTridiagonal_row_sum_mul hM.isTridiagonal] at h0
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add, hn,
        Matrix.transpose_apply] at h0
      rw [show (⟨0 + 1, by omega⟩ : Fin (d + 1)) = ⟨1, by omega⟩ from rfl,
        show (⟨0, by omega⟩ : Fin (d + 1)) = 0 from rfl]; linear_combination h0
    | succ n ih =>
      intro hn; have hj := hbal ⟨n + 1, by omega⟩
      rw [isTridiagonal_row_sum_mul hM.transpose.isTridiagonal,
        isTridiagonal_row_sum_mul hM.isTridiagonal] at hj
      have hp : 0 < (⟨n + 1, by omega⟩ : Fin (d + 1)).val := Nat.succ_pos _
      have hd' : (⟨n + 1, by omega⟩ : Fin (d + 1)).val < d := hn
      simp only [hp, hd', ↓reduceDIte, Matrix.transpose_apply] at hj
      rw [show (⟨(⟨n + 1, by omega⟩ : Fin (d + 1)).val - 1, by omega⟩ : Fin (d + 1)) =
            ⟨n, by omega⟩ from rfl,
        show (⟨(⟨n + 1, by omega⟩ : Fin (d + 1)).val + 1, by omega⟩ : Fin (d + 1)) =
            ⟨n + 2, by omega⟩ from rfl] at hj
      linear_combination hj + ih (Nat.lt_of_succ_lt hn)
  have hiff : ∀ n : ℕ, (hn : n ≤ d) → (lam ⟨n, by omega⟩ = 0 ↔ lam 0 = 0) := by
    intro n; induction n with
    | zero => intro _; rfl
    | succ n ih =>
      intro hn; have heq := hstep n (by omega)
      refine ⟨fun h0 ↦ (ih (by omega)).mp ?_, fun h0 ↦ ?_⟩
      · rw [h0, mul_zero] at heq
        exact (mul_eq_zero.mp heq.symm).resolve_left (hM.superdiag_ne_zero rfl)
      · rw [(ih (by omega)).mpr h0, mul_zero] at heq
        exact (mul_eq_zero.mp heq).resolve_left (hM.subdiag_ne_zero rfl)
  intro hi0
  have hall : ∀ k : Fin (d + 1), lam k = 0 := fun k ↦
    (hiff k.val (Nat.le_of_lt_succ k.isLt)).mpr ((hiff i.val (Nat.le_of_lt_succ i.isLt)).mp hi0)
  have hsum1 : ∑ k : Fin (d + 1), lam k = 1 := by
    simp only [lam, ← map_sum, ← Finset.sum_mul, Φ.sum_Estar, one_mul, Φ.trace_E 0]
  rw [Finset.sum_eq_zero fun k _ ↦ hall k] at hsum1; exact zero_ne_one hsum1
private lemma trace_Estar_mul_A_mul_Estar_mul_E_zero (Φ : LeonardSys K V d) {u : V}
    (hu_mem : u ∈ LinearMap.range (Φ.E 0)) (hu_ne : u ≠ 0) (i j : Fin (d + 1)) :
    LinearMap.trace K V (Φ.Estar i * Φ.A * Φ.Estar j * Φ.E 0) =
      LinearMap.toMatrix (Φ.dualProjBasis hu_mem hu_ne) (Φ.dualProjBasis hu_mem hu_ne) Φ.A i j *
        LinearMap.trace K V (Φ.Estar i * Φ.E 0) := by
  have hu0 : Φ.E 0 u = u := Φ.isStandardOrdering_E.1.apply_of_mem_range hu_mem
  have h1 : (Φ.E 0 * (Φ.Estar i * Φ.A * Φ.Estar j) * Φ.E 0) u =
      LinearMap.trace K V (Φ.Estar i * Φ.A * Φ.Estar j * Φ.E 0) • u := by
    rw [sandwich_self_eq_trace_smul Φ.isStandardOrdering_E.1 (Φ.Estar i * Φ.A * Φ.Estar j) 0,
      LinearMap.smul_apply, hu0]
  have hmid := Φ.isStandardOrdering_Estar.1.sandwich_apply_basis
    (Φ.dualProjBasis_mem_range_Estar hu_mem hu_ne) Φ.A i j j
  simp only [↓reduceIte] at hmid
  have hyj : (Φ.Estar i * Φ.A * Φ.Estar j) u =
      LinearMap.toMatrix (Φ.dualProjBasis hu_mem hu_ne) (Φ.dualProjBasis hu_mem hu_ne) Φ.A i j •
        Φ.dualProjBasis hu_mem hu_ne i := by
    rw [← hmid, end_mul_apply, end_mul_apply, end_mul_apply, end_mul_apply, dualProjBasis_apply,
      ← end_mul_apply (Φ.Estar j) (Φ.Estar j), Φ.isStandardOrdering_Estar.1.mul_self j]
  have hEyi : Φ.E 0 (Φ.dualProjBasis hu_mem hu_ne i) =
      LinearMap.trace K V (Φ.Estar i * Φ.E 0) • u := by
    calc Φ.E 0 (Φ.dualProjBasis hu_mem hu_ne i) = (Φ.E 0 * Φ.Estar i * Φ.E 0) u := by
          rw [end_mul_apply, end_mul_apply, hu0, dualProjBasis_apply]
      _ = _ := by rw [sandwich_self_eq_trace_smul Φ.isStandardOrdering_E.1 (Φ.Estar i) 0,
          LinearMap.smul_apply, hu0]
  have h2 : (Φ.E 0 * (Φ.Estar i * Φ.A * Φ.Estar j) * Φ.E 0) u =
      (LinearMap.toMatrix (Φ.dualProjBasis hu_mem hu_ne) (Φ.dualProjBasis hu_mem hu_ne) Φ.A i j *
        LinearMap.trace K V (Φ.Estar i * Φ.E 0)) • u := by
    rw [end_mul_apply, end_mul_apply, hu0, hyj, map_smul, hEyi, smul_smul]
  exact smul_left_injective K hu_ne (h1.symm.trans h2)
/-- Superdiagonal intersection numbers $b_k$ ($0 \le k < d$) of `Φ`. -/
noncomputable def interB (Φ : LeonardSys K V d) (k : Fin d) : K :=
  LinearMap.trace K V (Φ.Estar k.castSucc * Φ.A * Φ.Estar k.succ * Φ.E 0) /
    LinearMap.trace K V (Φ.Estar k.castSucc * Φ.E 0)
lemma interB_def (Φ : LeonardSys K V d) (k : Fin d) :
    Φ.interB k = LinearMap.trace K V (Φ.Estar k.castSucc * Φ.A * Φ.Estar k.succ * Φ.E 0) /
      LinearMap.trace K V (Φ.Estar k.castSucc * Φ.E 0) := rfl
/-- Subdiagonal intersection numbers $c_{k+1}$ ($0 \le k < d$) of `Φ`. -/
noncomputable def interC (Φ : LeonardSys K V d) (k : Fin d) : K :=
  LinearMap.trace K V (Φ.Estar k.succ * Φ.A * Φ.Estar k.castSucc * Φ.E 0) /
    LinearMap.trace K V (Φ.Estar k.succ * Φ.E 0)
lemma interC_def (Φ : LeonardSys K V d) (k : Fin d) :
    Φ.interC k = LinearMap.trace K V (Φ.Estar k.succ * Φ.A * Φ.Estar k.castSucc * Φ.E 0) /
      LinearMap.trace K V (Φ.Estar k.succ * Φ.E 0) := rfl
@[simp, grind =] theorem toMatrix_A_dualProjBasis_diag (Φ : LeonardSys K V d) {u : V}
    (hu_mem : u ∈ LinearMap.range (Φ.E 0)) (hu_ne : u ≠ 0) (i : Fin (d + 1)) :
    LinearMap.toMatrix (Φ.dualProjBasis hu_mem hu_ne) (Φ.dualProjBasis hu_mem hu_ne) Φ.A i i =
      Φ.interA i :=
  Φ.toMatrix_A_diag_of_mem_range_Estar (Φ.dualProjBasis_mem_range_Estar hu_mem hu_ne) i
@[simp, grind =] theorem toMatrix_A_dualProjBasis_superdiag (Φ : LeonardSys K V d) {u : V}
    (hu_mem : u ∈ LinearMap.range (Φ.E 0)) (hu_ne : u ≠ 0) (k : Fin d) :
    LinearMap.toMatrix (Φ.dualProjBasis hu_mem hu_ne) (Φ.dualProjBasis hu_mem hu_ne)
        Φ.A k.castSucc k.succ = Φ.interB k := by
  rw [interB_def, Φ.trace_Estar_mul_A_mul_Estar_mul_E_zero hu_mem hu_ne k.castSucc k.succ,
    mul_div_cancel_right₀ _ (Φ.trace_Estar_mul_E_zero_ne_zero k.castSucc)]
@[simp, grind =] theorem toMatrix_A_dualProjBasis_subdiag (Φ : LeonardSys K V d) {u : V}
    (hu_mem : u ∈ LinearMap.range (Φ.E 0)) (hu_ne : u ≠ 0) (k : Fin d) :
    LinearMap.toMatrix (Φ.dualProjBasis hu_mem hu_ne) (Φ.dualProjBasis hu_mem hu_ne)
        Φ.A k.succ k.castSucc = Φ.interC k := by
  rw [interC_def, Φ.trace_Estar_mul_A_mul_Estar_mul_E_zero hu_mem hu_ne k.succ k.castSucc,
    mul_div_cancel_right₀ _ (Φ.trace_Estar_mul_E_zero_ne_zero k.succ)]
/-- Off-tridiagonal entries of `Φ.A` in `Φ.dualProjBasis hu_mem hu_ne` vanish. -/
theorem toMatrix_A_dualProjBasis_eq_zero_of_dist_gt_one (Φ : LeonardSys K V d) {u : V}
    (hu_mem : u ∈ LinearMap.range (Φ.E 0)) (hu_ne : u ≠ 0) {i j : Fin (d + 1)}
    (hij : 1 < |(i : ℤ) - (j : ℤ)|) :
    LinearMap.toMatrix (Φ.dualProjBasis hu_mem hu_ne) (Φ.dualProjBasis hu_mem hu_ne) Φ.A i j =
      0 := (Φ.isLeonardBasis_dualProjBasis hu_mem hu_ne).2.eq_zero_of_dist_gt_one hij
/-- Every intersection number `Φ.interB k` is nonzero. -/
theorem interB_ne_zero (Φ : LeonardSys K V d) (k : Fin d) : Φ.interB k ≠ 0 := by
  rcases Φ.isStandardOrdering_E.1.exists_mem_range_ne_zero 0 with ⟨u, hu_mem, hu_ne⟩
  rw [← Φ.toMatrix_A_dualProjBasis_superdiag hu_mem hu_ne k]
  exact (Φ.isLeonardBasis_dualProjBasis hu_mem hu_ne).2.superdiag_ne_zero
    (by simp [Fin.val_castSucc])
/-- Every intersection number `Φ.interC k` is nonzero. -/
theorem interC_ne_zero (Φ : LeonardSys K V d) (k : Fin d) : Φ.interC k ≠ 0 := by
  rcases Φ.isStandardOrdering_E.1.exists_mem_range_ne_zero 0 with ⟨u, hu_mem, hu_ne⟩
  rw [← Φ.toMatrix_A_dualProjBasis_subdiag hu_mem hu_ne k]
  exact (Φ.isLeonardBasis_dualProjBasis hu_mem hu_ne).2.subdiag_ne_zero
    (by simp [Fin.val_castSucc])
@[simp, grind =] theorem down_interB (Φ : LeonardSys K V d) (k : Fin d) :
    Φ.down.interB k = Φ.interC (Fin.rev k) := by
  have hc : Fin.rev k.castSucc = (Fin.rev k).succ :=
    Fin.ext (by simp [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega)
  have hs : Fin.rev k.succ = (Fin.rev k).castSucc :=
    Fin.ext (by simp [Fin.val_rev, Fin.val_castSucc, Fin.val_succ])
  simp [interB_def, interC_def, hc, hs]
@[simp, grind =] theorem down_interC (Φ : LeonardSys K V d) (k : Fin d) :
    Φ.down.interC k = Φ.interB (Fin.rev k) := by simpa using (Φ.down.down_interB (Fin.rev k)).symm
@[simp, grind =] theorem mapAlgEquiv_interB (Φ : LeonardSys K V d)
    (σ : Module.End K V ≃ₐ[K] Module.End K V') (k : Fin d) :
    (Φ.mapAlgEquiv σ).interB k = Φ.interB k := by
  have h1 := trace_mul_primIdempotent_map_algEquiv Φ.isStandardOrdering_E.1 σ
    (Φ.Estar k.castSucc * Φ.A * Φ.Estar k.succ) 0
  have h2 := trace_mul_primIdempotent_map_algEquiv Φ.isStandardOrdering_E.1 σ (Φ.Estar k.castSucc) 0
  simp only [map_mul] at h1; simp [interB_def, h1, h2]
@[simp, grind =] theorem mapAlgEquiv_interC (Φ : LeonardSys K V d)
    (σ : Module.End K V ≃ₐ[K] Module.End K V') (k : Fin d) :
    (Φ.mapAlgEquiv σ).interC k = Φ.interC k := by
  have h1 := trace_mul_primIdempotent_map_algEquiv Φ.isStandardOrdering_E.1 σ
    (Φ.Estar k.succ * Φ.A * Φ.Estar k.castSucc) 0
  have h2 := trace_mul_primIdempotent_map_algEquiv Φ.isStandardOrdering_E.1 σ (Φ.Estar k.succ) 0
  simp only [map_mul] at h1; simp [interC_def, h1, h2]
/-- Isomorphic Leonard systems have the same `interB` sequence. -/
theorem IsIsomorphic.interB_eq {Φ : LeonardSys K V d} {Φ' : LeonardSys K V' d}
    (h : Φ.IsIsomorphic Φ') : Φ'.interB = Φ.interB := by
  rcases (isIsomorphic_iff_exists_mapAlgEquiv Φ Φ').mp h with ⟨σ, rfl⟩
  funext k; exact Φ.mapAlgEquiv_interB σ k
/-- Isomorphic Leonard systems have the same `interC` sequence. -/
theorem IsIsomorphic.interC_eq {Φ : LeonardSys K V d} {Φ' : LeonardSys K V' d}
    (h : Φ.IsIsomorphic Φ') : Φ'.interC = Φ.interC := by
  rcases (isIsomorphic_iff_exists_mapAlgEquiv Φ Φ').mp h with ⟨σ, rfl⟩
  funext k; exact Φ.mapAlgEquiv_interC σ k
/-- Row-sum relation `c_i + a_i + b_i = θ_0` for all `0 ≤ i ≤ d` (`c_0 = 0`, `b_d = 0`). -/
theorem interC_add_interA_add_interB (Φ : LeonardSys K V d) (i : Fin (d + 1)) :
    (if hi0 : 0 < (i : ℕ) then Φ.interC ⟨(i : ℕ) - 1, by omega⟩ else 0) + Φ.interA i +
      (if hid : (i : ℕ) < d then Φ.interB ⟨(i : ℕ), hid⟩ else 0) = Φ.theta 0 := by
  rcases Φ.isStandardOrdering_E.1.exists_mem_range_ne_zero 0 with ⟨u, hu_mem, hu_ne⟩
  have hrow := isTridiagonal_row_sum_mul
    (Φ.isLeonardBasis_dualProjBasis hu_mem hu_ne).2.isTridiagonal (fun _ ↦ (1 : K)) i
  simp only [mul_one, Φ.row_sum_toMatrix_A_dualProjBasis hu_mem hu_ne i,
    Φ.toMatrix_A_dualProjBasis_diag hu_mem hu_ne i] at hrow
  have hc : (if hi0 : 0 < (i : ℕ) then
      LinearMap.toMatrix (Φ.dualProjBasis hu_mem hu_ne) (Φ.dualProjBasis hu_mem hu_ne)
        Φ.A i ⟨(i : ℕ) - 1, by omega⟩ else 0) =
      if hi0 : 0 < (i : ℕ) then Φ.interC ⟨(i : ℕ) - 1, by omega⟩ else 0 := by
    split_ifs with hi0
    · let k : Fin d := ⟨(i : ℕ) - 1, by omega⟩
      exact (congrArg₂ _ (Fin.ext (by simp [k]; omega)) rfl).trans
        (Φ.toMatrix_A_dualProjBasis_subdiag hu_mem hu_ne k)
    · rfl
  have hb : (if hid : (i : ℕ) < d then
      LinearMap.toMatrix (Φ.dualProjBasis hu_mem hu_ne) (Φ.dualProjBasis hu_mem hu_ne)
        Φ.A i ⟨(i : ℕ) + 1, by omega⟩ else 0) =
      if hid : (i : ℕ) < d then Φ.interB ⟨(i : ℕ), hid⟩ else 0 := by
    split_ifs with hid
    · let k : Fin d := ⟨(i : ℕ), hid⟩
      exact (congrArg₂ _ (Fin.ext rfl) (Fin.ext rfl)).trans
        (Φ.toMatrix_A_dualProjBasis_superdiag hu_mem hu_ne k)
    · rfl
  rw [hc, hb] at hrow; exact hrow.symm
/-- Initial row-sum specialization `a_0 + b_0 = θ_0` for `1 ≤ d`. -/
theorem interA_zero_add_interB_zero (Φ : LeonardSys K V d) (hd : 1 ≤ d) :
    Φ.interA 0 + Φ.interB ⟨0, hd⟩ = Φ.theta 0 := by
  simpa [show 0 < d by omega] using Φ.interC_add_interA_add_interB 0
/-- Interior row-sum specialization `c_i + a_i + b_i = θ_0` for `0 < i < d`. -/
theorem interC_add_interA_add_interB_of_lt (Φ : LeonardSys K V d) {i : Fin (d + 1)}
    (hi0 : 0 < (i : ℕ)) (hid : (i : ℕ) < d) :
    Φ.interC ⟨(i : ℕ) - 1, by omega⟩ + Φ.interA i + Φ.interB ⟨(i : ℕ), hid⟩ = Φ.theta 0 := by
  simpa [hi0, hid] using Φ.interC_add_interA_add_interB i
/-- Terminal row-sum specialization `c_d + a_d = θ_0` for `1 ≤ d`. -/
theorem interC_last_add_interA_last (Φ : LeonardSys K V d) (hd : 1 ≤ d) :
    Φ.interC ⟨d - 1, by omega⟩ + Φ.interA ⟨d, Nat.lt_succ_self d⟩ = Φ.theta 0 := by
  simpa [show 0 < d by omega] using Φ.interC_add_interA_add_interB ⟨d, Nat.lt_succ_self d⟩
end DualProjBasisAndInterBC

section InterXKrylovAndProductFormula
variable {K V V' : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup V'] [Module K V'] {d : ℕ}
/-- Off-diagonal product invariant $x_{k+1} = \mathrm{tr}(E^*_{k+1} A E^*_k A)$ ($0 \le k < d$). -/
noncomputable def interX (Φ : LeonardSys K V d) (k : Fin d) : K :=
  LinearMap.trace K V (Φ.Estar k.succ * Φ.A * Φ.Estar k.castSucc * Φ.A)
lemma interX_def (Φ : LeonardSys K V d) (k : Fin d) :
    Φ.interX k = LinearMap.trace K V (Φ.Estar k.succ * Φ.A * Φ.Estar k.castSucc * Φ.A) := rfl
@[simp, grind =] theorem down_interX (Φ : LeonardSys K V d) (k : Fin d) :
    Φ.down.interX k = Φ.interX (Fin.rev k) := by
  have : FiniteDimensional K V := Φ.finiteDimensional
  have hs : Fin.rev k.succ = (Fin.rev k).castSucc :=
    Fin.ext (by simp [Fin.val_rev, Fin.val_castSucc, Fin.val_succ])
  have hc : Fin.rev k.castSucc = (Fin.rev k).succ :=
    Fin.ext (by simp [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega)
  rw [interX_def, down_A, down_Estar, Function.comp_apply, Function.comp_apply, hs, hc]
  simpa only [interX_def, mul_assoc] using LinearMap.trace_mul_comm K
    (Φ.Estar (Fin.rev k).castSucc * Φ.A) (Φ.Estar (Fin.rev k).succ * Φ.A)
@[simp, grind =] lemma ddown_interX (Φ : LeonardSys K V d) (k : Fin d) :
    Φ.ddown.interX k = Φ.interX k := rfl
/-- Off-diagonal entry product of `Φ.A` in any `Estar`-adapted basis equals `Φ.interX k`. -/
theorem toMatrix_A_subdiag_mul_superdiag_of_mem_range_Estar (Φ : LeonardSys K V d)
    {b : Module.Basis (Fin (d + 1)) K V} (hb : ∀ i : Fin (d + 1), b i ∈ LinearMap.range (Φ.Estar i))
    (k : Fin d) : LinearMap.toMatrix b b Φ.A k.succ k.castSucc *
        LinearMap.toMatrix b b Φ.A k.castSucc k.succ = Φ.interX k := by
  let hEs := Φ.isStandardOrdering_Estar.1
  have hsand : Φ.Estar k.succ * (Φ.A * Φ.Estar k.castSucc * Φ.A) * Φ.Estar k.succ =
      (LinearMap.toMatrix b b Φ.A k.succ k.castSucc *
        LinearMap.toMatrix b b Φ.A k.castSucc k.succ) • Φ.Estar k.succ := by
    refine b.ext fun j ↦ ?_
    have h1 := hEs.sandwich_apply_basis hb Φ.A k.castSucc k.succ j
    have h2 := hEs.sandwich_apply_basis hb Φ.A k.succ k.castSucc k.castSucc
    simp only [↓reduceIte] at h2
    have hlhs : (Φ.Estar k.succ * (Φ.A * Φ.Estar k.castSucc * Φ.A) * Φ.Estar k.succ) (b j) =
        (Φ.Estar k.succ * Φ.A * Φ.Estar k.castSucc)
          ((Φ.Estar k.castSucc * Φ.A * Φ.Estar k.succ) (b j)) := by
      simp only [end_mul_apply]; congr 2
      rw [← end_mul_apply (Φ.Estar k.castSucc) (Φ.Estar k.castSucc), hEs.mul_self]
    rw [hlhs, h1]; by_cases hjs : k.succ = j
    · subst hjs; simp only [↓reduceIte, map_smul, h2, smul_smul, LinearMap.smul_apply,
        hEs.apply_of_mem_range (hb k.succ), mul_comm]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hjs, map_zero, LinearMap.smul_apply,
        hEs.apply_of_mem_range_of_ne hjs (hb j), smul_zero]
  have htr := sandwich_self_eq_trace_smul hEs (Φ.A * Φ.Estar k.castSucc * Φ.A) k.succ
  have heq : LinearMap.trace K V ((Φ.A * Φ.Estar k.castSucc * Φ.A) * Φ.Estar k.succ) =
      Φ.interX k := by
    have : FiniteDimensional K V := Φ.finiteDimensional
    simpa only [interX_def, mul_assoc] using
      LinearMap.trace_mul_comm K (Φ.A * Φ.Estar k.castSucc * Φ.A) (Φ.Estar k.succ)
  rw [heq] at htr; exact smul_left_injective K (hEs.ne_zero k.succ) (hsand.symm.trans htr)
@[simp, grind =] theorem mapAlgEquiv_interX (Φ : LeonardSys K V d)
    (σ : Module.End K V ≃ₐ[K] Module.End K V') (k : Fin d) :
    (Φ.mapAlgEquiv σ).interX k = Φ.interX k := by
  have : FiniteDimensional K V := Φ.finiteDimensional
  have : FiniteDimensional K V' := (Φ.mapAlgEquiv σ).finiteDimensional
  have h := trace_mul_primIdempotent_map_algEquiv Φ.isStandardOrdering_Estar.1 σ
    (Φ.A * Φ.Estar k.castSucc * Φ.A) k.succ
  rw [LinearMap.trace_mul_comm K _ (σ (Φ.Estar k.succ)),
    LinearMap.trace_mul_comm K _ (Φ.Estar k.succ)] at h
  simp only [map_mul] at h
  simpa only [interX_def, mapAlgEquiv_A, mapAlgEquiv_Estar, Function.comp_apply, mul_assoc] using h
/-- Isomorphic Leonard systems have the same `interX` sequence. -/
theorem IsIsomorphic.interX_eq {Φ : LeonardSys K V d} {Φ' : LeonardSys K V' d}
    (h : Φ.IsIsomorphic Φ') : Φ'.interX = Φ.interX := by
  rcases (isIsomorphic_iff_exists_mapAlgEquiv Φ Φ').mp h with ⟨σ, rfl⟩
  funext k; exact Φ.mapAlgEquiv_interX σ k
@[simp, grind =] theorem affine_interX (Φ : LeonardSys K V d) (ξ ζ ξstar ζstar : K)
    (hξ : ξ ≠ 0) (hξstar : ξstar ≠ 0) (k : Fin d) :
    (Φ.affine ξ ζ ξstar ζstar hξ hξstar).interX k = ξ ^ 2 * Φ.interX k := by
  let b := Φ.isStandardOrdering_Estar.1.someBasis
  have hb : ∀ i : Fin (d + 1),
      b i ∈ LinearMap.range ((Φ.affine ξ ζ ξstar ζstar hξ hξstar).Estar i) :=
    Φ.isStandardOrdering_Estar.1.someBasis_mem_range
  rw [← (Φ.affine ξ ζ ξstar ζstar hξ hξstar).toMatrix_A_subdiag_mul_superdiag_of_mem_range_Estar
    hb k, ← Φ.toMatrix_A_subdiag_mul_superdiag_of_mem_range_Estar
    Φ.isStandardOrdering_Estar.1.someBasis_mem_range k, affine_A]
  have hne : k.succ ≠ k.castSucc := Fin.ne_of_val_ne (by simp [Fin.val_castSucc])
  simp only [b, map_add, map_smul, LinearMap.toMatrix_algebraMap, Matrix.add_apply,
    Matrix.smul_apply, Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hne,
    Matrix.diagonal_apply_ne _ hne.symm, smul_eq_mul, add_zero]; ring

/-- Diagonal and off-diagonal entry products of `Φ.A` in any Leonard basis for `(Φ.Astar, Φ.A)`. -/
theorem toMatrix_A_of_isLeonardBasis (Φ : LeonardSys K V d) {b : Module.Basis (Fin (d + 1)) K V}
    (hb : IsLeonardBasis Φ.Astar Φ.A b) :
    ((∀ i : Fin (d + 1), LinearMap.toMatrix b b Φ.A i i = Φ.interA i) ∧
      ∀ k : Fin d, LinearMap.toMatrix b b Φ.A k.succ k.castSucc *
        LinearMap.toMatrix b b Φ.A k.castSucc k.succ = Φ.interX k) ∨
    ((∀ i : Fin (d + 1), LinearMap.toMatrix b b Φ.A i i = Φ.interA (Fin.rev i)) ∧
      ∀ k : Fin d, LinearMap.toMatrix b b Φ.A k.succ k.castSucc *
        LinearMap.toMatrix b b Φ.A k.castSucc k.succ = Φ.interX (Fin.rev k)) := by
  have hbE := Φ.isStandardOrdering_E.isLeonardBasis_of_mem_range
    Φ.isStandardOrdering_E.1.someBasis_mem_range
  have hstd : IsStandardOrdering Φ.Astar Φ.A (basisIdempotent Φ.Astar b) :=
    isStandardOrdering_basisIdempotent hb hbE
  have hmem : ∀ i : Fin (d + 1), b i ∈ LinearMap.range (basisIdempotent Φ.Astar b i) := fun i ↦
    ⟨b i, by simp [basisIdempotent_apply_basis hb hbE i i]⟩
  rcases Φ.isStandardOrdering_Estar.eq_or_eq_rev hstd with heq | hrev
  · left; have hmem' : ∀ i : Fin (d + 1), b i ∈ LinearMap.range (Φ.Estar i) :=
      fun i ↦ congr_fun heq i ▸ hmem i
    exact ⟨Φ.toMatrix_A_diag_of_mem_range_Estar hmem',
      Φ.toMatrix_A_subdiag_mul_superdiag_of_mem_range_Estar hmem'⟩
  · right; have hmem' : ∀ i : Fin (d + 1), b i ∈ LinearMap.range (Φ.down.Estar i) := fun i ↦ by
      rw [down_Estar]; exact congr_fun hrev i ▸ hmem i
    exact ⟨fun i ↦ by simpa using Φ.down.toMatrix_A_diag_of_mem_range_Estar hmem' i,
      fun k ↦ by simpa using Φ.down.toMatrix_A_subdiag_mul_superdiag_of_mem_range_Estar hmem' k⟩
/-- Factorization `Φ.interX k = Φ.interB k * Φ.interC k` ($x_{k+1} = b_k c_{k+1}$). -/
theorem interX_eq_interB_mul_interC (Φ : LeonardSys K V d) (k : Fin d) :
    Φ.interX k = Φ.interB k * Φ.interC k := by
  rcases Φ.isStandardOrdering_E.1.exists_mem_range_ne_zero 0 with ⟨u, hu_mem, hu_ne⟩
  rw [← Φ.toMatrix_A_subdiag_mul_superdiag_of_mem_range_Estar
    (Φ.dualProjBasis_mem_range_Estar hu_mem hu_ne) k,
    Φ.toMatrix_A_dualProjBasis_subdiag hu_mem hu_ne k,
    Φ.toMatrix_A_dualProjBasis_superdiag hu_mem hu_ne k, mul_comm]
/-- Every off-diagonal product invariant `Φ.interX k` is nonzero. -/
theorem interX_ne_zero (Φ : LeonardSys K V d) (k : Fin d) : Φ.interX k ≠ 0 := by
  rw [Φ.interX_eq_interB_mul_interC k]; exact mul_ne_zero (Φ.interB_ne_zero k) (Φ.interC_ne_zero k)
private lemma Estar_pow_A_eq_smul_adaptedBasisAtZero (Φ : LeonardSys K V d) {v : V}
    (hv_mem : v ∈ LinearMap.range (Φ.Estar 0)) (hv_ne : v ≠ 0) (r : ℕ) (m : Fin (d + 1)) :
    Φ.Estar m ((Φ.A ^ r) v) =
      ((LinearMap.toMatrix (adaptedBasisAtZero Φ.isStandardOrdering_Estar.1 hv_mem hv_ne)
        (adaptedBasisAtZero Φ.isStandardOrdering_Estar.1 hv_mem hv_ne) Φ.A) ^ r) m 0 •
        adaptedBasisAtZero Φ.isStandardOrdering_Estar.1 hv_mem hv_ne m := by
  let bstar := adaptedBasisAtZero Φ.isStandardOrdering_Estar.1 hv_mem hv_ne
  have hv0 : v = bstar 0 := (adaptedBasisAtZero_zero Φ.isStandardOrdering_Estar.1 hv_mem hv_ne).symm
  have hexp : (Φ.A ^ r) v =
      ∑ j : Fin (d + 1), ((LinearMap.toMatrix bstar bstar Φ.A) ^ r) j 0 • bstar j := by
    rw [hv0]; conv_lhs => rw [← bstar.sum_repr ((Φ.A ^ r) (bstar 0))]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← LinearMap.toMatrix_apply, LinearMap.toMatrix_pow]
  rw [hexp, map_sum, Finset.sum_eq_single m]
  · rw [map_smul, Φ.isStandardOrdering_Estar.1.apply_of_mem_range
      (adaptedBasisAtZero_mem_range Φ.isStandardOrdering_Estar.1 hv_mem hv_ne m)]
  · intro j _ hjm; rw [map_smul, Φ.isStandardOrdering_Estar.1.apply_of_mem_range_of_ne hjm.symm
      (adaptedBasisAtZero_mem_range Φ.isStandardOrdering_Estar.1 hv_mem hv_ne j), smul_zero]
  · simp
/-- For nonzero `v ∈ E^*_0 V`, every Krylov projection `Φ.Estar i ((Φ.A ^ i) v)` is nonzero. -/
theorem Estar_pow_A_apply_ne_zero_of_mem_range_Estar_zero (Φ : LeonardSys K V d) {v : V}
    (hv_mem : v ∈ LinearMap.range (Φ.Estar 0)) (hv_ne : v ≠ 0) (i : Fin (d + 1)) :
    Φ.Estar i ((Φ.A ^ (i : ℕ)) v) ≠ 0 := by
  have hM := (Φ.isStandardOrdering_Estar.isLeonardBasis_of_mem_range
    (adaptedBasisAtZero_mem_range Φ.isStandardOrdering_Estar.1 hv_mem hv_ne)).2
  rw [Φ.Estar_pow_A_eq_smul_adaptedBasisAtZero hv_mem hv_ne (i : ℕ) i]
  exact smul_ne_zero (hM.pow_apply_ne_zero_of_eq (by simp))
    ((adaptedBasisAtZero Φ.isStandardOrdering_Estar.1 hv_mem hv_ne).ne_zero i)

/-- Normalized *Krylov-projected basis* `i ↦ Φ.Estar i ((Φ.A ^ (i : ℕ)) v)` (`0 ≠ v ∈ E^*_0 V`). -/
noncomputable def krylovProjBasis (Φ : LeonardSys K V d) {v : V}
    (hv_mem : v ∈ LinearMap.range (Φ.Estar 0)) (hv_ne : v ≠ 0) : Module.Basis (Fin (d + 1)) K V :=
  Φ.isStandardOrdering_Estar.1.basisOfMemRange (fun i ↦ Φ.Estar i ((Φ.A ^ (i : ℕ)) v))
    (fun _ ↦ ⟨_, rfl⟩) (Φ.Estar_pow_A_apply_ne_zero_of_mem_range_Estar_zero hv_mem hv_ne)
@[simp, grind =] lemma krylovProjBasis_apply (Φ : LeonardSys K V d) {v : V}
    (hv_mem : v ∈ LinearMap.range (Φ.Estar 0)) (hv_ne : v ≠ 0) (i : Fin (d + 1)) :
    Φ.krylovProjBasis hv_mem hv_ne i = Φ.Estar i ((Φ.A ^ (i : ℕ)) v) :=
  IsPrimIdempotentOrdering.basisOfMemRange_apply _ _ _ _ i
@[grind =] lemma krylovProjBasis_zero (Φ : LeonardSys K V d) {v : V}
    (hv_mem : v ∈ LinearMap.range (Φ.Estar 0)) (hv_ne : v ≠ 0) :
    Φ.krylovProjBasis hv_mem hv_ne 0 = v := by
  rw [krylovProjBasis_apply, Fin.val_zero, pow_zero, end_one_apply]
  exact Φ.isStandardOrdering_Estar.1.apply_of_mem_range hv_mem
/-- Every vector `Φ.krylovProjBasis hv_mem hv_ne i` lies in `LinearMap.range (Φ.Estar i)`. -/
theorem krylovProjBasis_mem_range_Estar (Φ : LeonardSys K V d) {v : V}
    (hv_mem : v ∈ LinearMap.range (Φ.Estar 0)) (hv_ne : v ≠ 0) (i : Fin (d + 1)) :
    Φ.krylovProjBasis hv_mem hv_ne i ∈ LinearMap.range (Φ.Estar i) := by
  rw [krylovProjBasis_apply]; exact ⟨_, rfl⟩
/-- `Φ.krylovProjBasis hv_mem hv_ne` is a Leonard basis for `(Φ.Astar, Φ.A)`. -/
theorem isLeonardBasis_krylovProjBasis (Φ : LeonardSys K V d) {v : V}
    (hv_mem : v ∈ LinearMap.range (Φ.Estar 0)) (hv_ne : v ≠ 0) :
    IsLeonardBasis Φ.Astar Φ.A (Φ.krylovProjBasis hv_mem hv_ne) :=
  Φ.isStandardOrdering_Estar.isLeonardBasis_of_mem_range
    (Φ.krylovProjBasis_mem_range_Estar hv_mem hv_ne)
@[simp, grind =] theorem toMatrix_Astar_krylovProjBasis (Φ : LeonardSys K V d) {v : V}
    (hv_mem : v ∈ LinearMap.range (Φ.Estar 0)) (hv_ne : v ≠ 0) :
    LinearMap.toMatrix (Φ.krylovProjBasis hv_mem hv_ne) (Φ.krylovProjBasis hv_mem hv_ne) Φ.Astar =
      Matrix.diagonal Φ.thetaStar :=
  Φ.isStandardOrdering_Estar.1.toMatrix_eq_diagonal
    (Φ.krylovProjBasis_mem_range_Estar hv_mem hv_ne)
@[simp, grind =] theorem toMatrix_A_krylovProjBasis_diag (Φ : LeonardSys K V d) {v : V}
    (hv_mem : v ∈ LinearMap.range (Φ.Estar 0)) (hv_ne : v ≠ 0) (i : Fin (d + 1)) :
    LinearMap.toMatrix (Φ.krylovProjBasis hv_mem hv_ne) (Φ.krylovProjBasis hv_mem hv_ne) Φ.A i i =
      Φ.interA i :=
  Φ.toMatrix_A_diag_of_mem_range_Estar (Φ.krylovProjBasis_mem_range_Estar hv_mem hv_ne) i
@[simp, grind =] theorem toMatrix_A_krylovProjBasis_subdiag (Φ : LeonardSys K V d) {v : V}
    (hv_mem : v ∈ LinearMap.range (Φ.Estar 0)) (hv_ne : v ≠ 0) (k : Fin d) :
    LinearMap.toMatrix (Φ.krylovProjBasis hv_mem hv_ne) (Φ.krylovProjBasis hv_mem hv_ne)
        Φ.A k.succ k.castSucc = 1 := by
  have hM := (Φ.isStandardOrdering_Estar.isLeonardBasis_of_mem_range
    (adaptedBasisAtZero_mem_range Φ.isStandardOrdering_Estar.1 hv_mem hv_ne)).2
  have hdecomp : (Φ.A ^ (k : ℕ)) v = ∑ m : Fin (d + 1), Φ.Estar m ((Φ.A ^ (k : ℕ)) v) := by
    rw [← LinearMap.sum_apply, Φ.sum_Estar, end_one_apply]
  have hstep : Φ.krylovProjBasis hv_mem hv_ne k.succ =
      (Φ.Estar k.succ * Φ.A * Φ.Estar k.castSucc) (Φ.krylovProjBasis hv_mem hv_ne k.castSucc) := by
    have hpow : Φ.krylovProjBasis hv_mem hv_ne k.succ =
        Φ.Estar k.succ (Φ.A ((Φ.A ^ (k : ℕ)) v)) := by
      rw [krylovProjBasis_apply, Fin.val_succ, pow_succ', end_mul_apply]
    rw [hpow, hdecomp, map_sum, map_sum, Finset.sum_eq_single k.castSucc]
    · simp only [krylovProjBasis_apply, Fin.val_castSucc, end_mul_apply]; congr 2
      rw [← end_mul_apply (Φ.Estar k.castSucc) (Φ.Estar k.castSucc),
        Φ.isStandardOrdering_Estar.1.mul_self]
    · intro m _ hmk; rcases lt_trichotomy (m : ℕ) (k : ℕ) with hlt | heq | hgt
      · have hdist : 1 < |(k.succ : ℤ) - (m : ℤ)| := by rw [lt_abs]; simp [Fin.val_succ]; omega
        have hidem : Φ.Estar m ((Φ.A ^ (k : ℕ)) v) =
            Φ.Estar m (Φ.Estar m ((Φ.A ^ (k : ℕ)) v)) := by
          rw [← end_mul_apply (Φ.Estar m) (Φ.Estar m), Φ.isStandardOrdering_Estar.1.mul_self]
        rw [hidem]; change (Φ.Estar k.succ * Φ.A * Φ.Estar m) (Φ.Estar m ((Φ.A ^ (k : ℕ)) v)) = 0
        rw [Φ.isStandardOrdering_Estar.mul_eq_zero_of_dist_gt_one hdist, LinearMap.zero_apply]
      · exact absurd (Fin.ext (by simpa [Fin.val_castSucc] using heq)) hmk
      · rw [Φ.Estar_pow_A_eq_smul_adaptedBasisAtZero hv_mem hv_ne (k : ℕ) m,
          hM.isTridiagonal.pow_apply_eq_zero_of_lt (by simp [hgt]), zero_smul, map_zero, map_zero]
    · simp
  have hsand := Φ.isStandardOrdering_Estar.1.sandwich_apply_basis
    (Φ.krylovProjBasis_mem_range_Estar hv_mem hv_ne) Φ.A k.succ k.castSucc k.castSucc
  simp only [↓reduceIte] at hsand; rw [hsand] at hstep
  have h1 : (1 : K) • Φ.krylovProjBasis hv_mem hv_ne k.succ =
      LinearMap.toMatrix (Φ.krylovProjBasis hv_mem hv_ne) (Φ.krylovProjBasis hv_mem hv_ne)
        Φ.A k.succ k.castSucc • Φ.krylovProjBasis hv_mem hv_ne k.succ := by rwa [one_smul]
  exact (smul_left_injective K ((Φ.krylovProjBasis hv_mem hv_ne).ne_zero k.succ) h1).symm
@[simp, grind =] theorem toMatrix_A_krylovProjBasis_superdiag (Φ : LeonardSys K V d) {v : V}
    (hv_mem : v ∈ LinearMap.range (Φ.Estar 0)) (hv_ne : v ≠ 0) (k : Fin d) :
    LinearMap.toMatrix (Φ.krylovProjBasis hv_mem hv_ne) (Φ.krylovProjBasis hv_mem hv_ne)
        Φ.A k.castSucc k.succ = Φ.interX k := by
  have h := Φ.toMatrix_A_subdiag_mul_superdiag_of_mem_range_Estar
    (Φ.krylovProjBasis_mem_range_Estar hv_mem hv_ne) k
  rwa [Φ.toMatrix_A_krylovProjBasis_subdiag hv_mem hv_ne k, one_mul] at h

/-- Terwilliger's formula expressing `Φ.interB k` in terms of `Φ.firstSplitSeq k` and `tauPoly`. -/
theorem interB_eq_firstSplitSeq_mul (Φ : LeonardSys K V d) (k : Fin d) :
    Φ.interB k = Φ.firstSplitSeq k * (tauPoly Φ.thetaStar k).eval (Φ.thetaStar k.castSucc) /
        (tauPoly Φ.thetaStar ((k : ℕ) + 1)).eval (Φ.thetaStar k.succ) := by
  rcases Φ.isStandardOrdering_E.1.exists_mem_range_ne_zero 0 with ⟨u, hu_mem, hu_ne⟩
  have hu_dual : u ∈ LinearMap.range (Φ.dual.Estar 0) := hu_mem
  let wstar := Φ.dual.splitBasisOfMemRange hu_dual hu_ne
  have hw_split : Φ.dual.IsSplitBasis wstar Φ.firstSplitSeq := by
    rw [← Φ.dual_firstSplitSeq]; exact Φ.dual.isSplitBasis_splitBasisOfMemRange hu_dual hu_ne
  have hAw : Φ.A (wstar k.succ) =
      Φ.firstSplitSeq k • wstar k.castSucc + Φ.theta k.succ • wstar k.succ := by
    have hmat : LinearMap.toMatrix wstar wstar Φ.A =
        Matrix.splitUpperBidiag Φ.theta Φ.firstSplitSeq := hw_split.2
    refine wstar.repr.injective (Finsupp.ext fun i ↦ ?_)
    rw [← LinearMap.toMatrix_apply, hmat, map_add, map_smul, map_smul, wstar.repr_self,
      wstar.repr_self, add_apply, smul_apply, smul_apply, smul_eq_mul,
      smul_eq_mul, Finsupp.single_apply, Finsupp.single_apply]
    by_cases his : i = k.succ
    · subst his; simp [(Fin.castSucc_lt_succ (i := k)).ne']
    · by_cases hik : i = k.castSucc
      · subst hik; simp [his]
      · have hsup : (i : ℕ) + 1 ≠ (k.succ : ℕ) := fun h ↦
          hik (Fin.ext (by simp [Fin.val_succ] at h; simp [Fin.val_castSucc]; omega))
        rw [Matrix.splitUpperBidiag_eq_zero_of_ne _ _ his hsup]; simp [hik, his]
  have hw_exp : ∀ m : Fin (d + 1), wstar m = ∑ j : Fin (d + 1),
        (tauPoly Φ.thetaStar m).eval (Φ.thetaStar j) • Φ.dualProjBasis hu_mem hu_ne j := fun m ↦ by
    have hpoly_y : ∀ (p : K[X]) (j : Fin (d + 1)),
        (Polynomial.aeval Φ.Astar p) (Φ.dualProjBasis hu_mem hu_ne j) =
          p.eval (Φ.thetaStar j) • Φ.dualProjBasis hu_mem hu_ne j := fun p j ↦ by
      induction p using Polynomial.induction_on' with
      | add p q ihp ihq => rw [map_add, LinearMap.add_apply, ihp, ihq, eval_add, add_smul]
      | monomial n a =>
        have hpow : ∀ r : ℕ, (Φ.Astar ^ r) (Φ.dualProjBasis hu_mem hu_ne j) =
            (Φ.thetaStar j) ^ r • Φ.dualProjBasis hu_mem hu_ne j := fun r ↦ by
          induction r with
          | zero => rw [pow_zero, pow_zero, end_one_apply, one_smul]
          | succ r ihr =>
            rw [pow_succ', end_mul_apply, ihr, map_smul,
              Φ.isStandardOrdering_Estar.1.apply_A_adapted
                (Φ.dualProjBasis_mem_range_Estar hu_mem hu_ne) j, ← Φ.thetaStar_def, smul_smul,
              pow_succ]
        rw [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one, end_mul_apply,
          hpow n, LinearMap.smul_apply, end_one_apply, smul_smul]
    rw [show wstar m = (Polynomial.aeval Φ.Astar (tauPoly Φ.thetaStar m)) u from
      Φ.dual.splitBasisOfMemRange_apply hu_dual hu_ne m]
    conv_lhs => rw [← Φ.sum_dualProjBasis hu_mem hu_ne]
    rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ hpoly_y _ j
  have hEw : ∀ (i m : Fin (d + 1)), Φ.Estar i (wstar m) =
      (tauPoly Φ.thetaStar m).eval (Φ.thetaStar i) • Φ.dualProjBasis hu_mem hu_ne i := fun i m ↦ by
    rw [hw_exp m, map_sum, Finset.sum_eq_single i]
    · rw [map_smul, Φ.isStandardOrdering_Estar.1.apply_of_mem_range
        (Φ.dualProjBasis_mem_range_Estar hu_mem hu_ne i)]
    · intro j _ hji; rw [map_smul, Φ.isStandardOrdering_Estar.1.apply_of_mem_range_of_ne hji.symm
        (Φ.dualProjBasis_mem_range_Estar hu_mem hu_ne j), smul_zero]
    · simp
  have hrhs : Φ.Estar k.castSucc (Φ.A (wstar k.succ)) =
      (Φ.firstSplitSeq k * (tauPoly Φ.thetaStar k).eval (Φ.thetaStar k.castSucc)) •
        Φ.dualProjBasis hu_mem hu_ne k.castSucc := by
    have hlt : (k.castSucc : ℕ) < (k.succ : ℕ) := by rw [Fin.val_castSucc, Fin.val_succ]; omega
    rw [hAw, map_add, map_smul, map_smul, hEw k.castSucc k.castSucc, hEw k.castSucc k.succ,
      eval_tauPoly_eq_zero_of_lt Φ.thetaStar hlt, zero_smul, smul_zero, add_zero,
      Fin.val_castSucc, smul_smul]
  have hlhs : Φ.Estar k.castSucc (Φ.A (wstar k.succ)) =
      ((tauPoly Φ.thetaStar ((k : ℕ) + 1)).eval (Φ.thetaStar k.succ) * Φ.interB k) •
        Φ.dualProjBasis hu_mem hu_ne k.castSucc := by
    rw [hw_exp k.succ, map_sum, map_sum, Finset.sum_eq_single k.succ]
    · rw [map_smul, map_smul]
      have hs := Φ.isStandardOrdering_Estar.1.sandwich_apply_basis
        (Φ.dualProjBasis_mem_range_Estar hu_mem hu_ne) Φ.A k.castSucc k.succ k.succ
      simp only [↓reduceIte, Φ.toMatrix_A_dualProjBasis_superdiag hu_mem hu_ne k] at hs
      have hAy : Φ.Estar k.castSucc (Φ.A (Φ.dualProjBasis hu_mem hu_ne k.succ)) =
          Φ.interB k • Φ.dualProjBasis hu_mem hu_ne k.castSucc := by
        rw [← hs, end_mul_apply, end_mul_apply, Φ.isStandardOrdering_Estar.1.apply_of_mem_range
          (Φ.dualProjBasis_mem_range_Estar hu_mem hu_ne k.succ)]
      rw [hAy, Fin.val_succ, smul_smul]
    · intro j _ hjs; rcases lt_trichotomy (j : ℕ) (k.succ : ℕ) with hlt | heq | hgt
      · rw [eval_tauPoly_eq_zero_of_lt Φ.thetaStar hlt, zero_smul, map_zero, map_zero]
      · exact absurd (Fin.ext heq) hjs
      · have hdist : 1 < |(k.castSucc : ℤ) - (j : ℤ)| := by
          rw [lt_abs]; simp [Fin.val_castSucc]; simp [Fin.val_succ] at hgt; omega
        rw [map_smul, map_smul]
        conv_lhs => rw [(Φ.isStandardOrdering_Estar.1.apply_of_mem_range
          (Φ.dualProjBasis_mem_range_Estar hu_mem hu_ne j)).symm]
        change _ • (Φ.Estar k.castSucc * Φ.A * Φ.Estar j) (Φ.dualProjBasis hu_mem hu_ne j) = 0
        rw [Φ.isStandardOrdering_Estar.mul_eq_zero_of_dist_gt_one hdist, LinearMap.zero_apply,
          smul_zero]
    · simp
  have heq : (tauPoly Φ.thetaStar ((k : ℕ) + 1)).eval (Φ.thetaStar k.succ) * Φ.interB k =
      Φ.firstSplitSeq k * (tauPoly Φ.thetaStar k).eval (Φ.thetaStar k.castSucc) :=
    smul_left_injective K ((Φ.dualProjBasis hu_mem hu_ne).ne_zero k.castSucc) (hlhs.symm.trans hrhs)
  exact eq_div_of_mul_eq
    (eval_tauPoly_ne_zero Φ.injective_thetaStar k.succ (by simp [Fin.val_succ]))
    (by linear_combination heq)

/-- Terwilliger's formula expressing `Φ.interC k` in terms of `Φ.secondSplitSeq k` and `etaPoly`. -/
theorem interC_eq_secondSplitSeq_mul (Φ : LeonardSys K V d) (k : Fin d) :
    Φ.interC k =
      Φ.secondSplitSeq k * (etaPoly Φ.thetaStar (d - 1 - (k : ℕ))).eval (Φ.thetaStar k.succ) /
        (etaPoly Φ.thetaStar (d - (k : ℕ))).eval (Φ.thetaStar k.castSucc) := by
  have h := Φ.down.interB_eq_firstSplitSeq_mul (Fin.rev k)
  have hc : Fin.rev (Fin.rev k).castSucc = k.succ :=
    Fin.ext (by simp [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega)
  have hs : Fin.rev (Fin.rev k).succ = k.castSucc :=
    Fin.ext (by have := k.isLt; simp [Fin.val_rev, Fin.val_castSucc, Fin.val_succ]; omega)
  have hv2 : (Fin.rev k : ℕ) + 1 = d - (k : ℕ) := by have := k.isLt; simp [Fin.val_rev]; omega
  have hv1 : (Fin.rev k : ℕ) = d - 1 - (k : ℕ) := by simp [Fin.val_rev]; omega
  rwa [down_interB, Fin.rev_rev, down_firstSplitSeq, Function.comp_apply, Fin.rev_rev,
    down_thetaStar, ← etaPoly_def, ← etaPoly_def, Function.comp_apply, Function.comp_apply,
    hc, hs, hv2, hv1] at h
/-- Product denominator `(tauPoly Φ.thetaStar (k + 1)).eval (Φ.thetaStar k.succ) *
(etaPoly Φ.thetaStar (d - k)).eval (Φ.thetaStar k.castSucc)` is nonzero. -/
theorem eval_tauPoly_mul_eval_etaPoly_ne_zero (Φ : LeonardSys K V d) (k : Fin d) :
    (tauPoly Φ.thetaStar ((k : ℕ) + 1)).eval (Φ.thetaStar k.succ) *
      (etaPoly Φ.thetaStar (d - (k : ℕ))).eval (Φ.thetaStar k.castSucc) ≠ 0 :=
  mul_ne_zero (eval_tauPoly_ne_zero Φ.injective_thetaStar k.succ (by simp [Fin.val_succ]))
    (eval_etaPoly_ne_zero Φ.injective_thetaStar k.castSucc (by simp [Fin.val_castSucc]))

/-- Terwilliger's closed-form off-diagonal product formula for `Φ.interX k`. -/
theorem interX_eq_splitSeq_mul (Φ : LeonardSys K V d) (k : Fin d) :
    Φ.interX k = Φ.firstSplitSeq k * Φ.secondSplitSeq k *
        ((tauPoly Φ.thetaStar k).eval (Φ.thetaStar k.castSucc) *
          (etaPoly Φ.thetaStar (d - 1 - (k : ℕ))).eval (Φ.thetaStar k.succ)) /
        ((tauPoly Φ.thetaStar ((k : ℕ) + 1)).eval (Φ.thetaStar k.succ) *
          (etaPoly Φ.thetaStar (d - (k : ℕ))).eval (Φ.thetaStar k.castSucc)) := by
  rw [Φ.interX_eq_interB_mul_interC k, Φ.interB_eq_firstSplitSeq_mul k,
    Φ.interC_eq_secondSplitSeq_mul k, div_mul_div_comm]; congr 1; ring
end InterXKrylovAndProductFormula

section Witnesses
/-- Concrete positive witness on `Fin 2 → ℚ`: a bipartite Leonard system of diameter `1`. -/
theorem exists_isBipartite_fin_two :
    ∃ Φ : LeonardSys ℚ (Fin 2 → ℚ) 1, Φ.IsBipartite ∧ Φ.formsLeonardPair.IsBipartite ∧
      Φ.interB 0 ≠ 0 ∧ Φ.interC 0 ≠ 0 ∧ Φ.interX 0 ≠ 0 := by
  let b₀ : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) := Pi.basisFun ℚ (Fin 2)
  let M : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![1, -1]
  let Mstar : Matrix (Fin 2) (Fin 2) ℚ :=
    Matrix.tridiagonalMatrix (fun _ ↦ (1 : ℚ)) (fun _ ↦ 0) (fun _ ↦ 1) 2
  let eP : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun v ↦ ![v 0 + v 1, v 0 - v 1]
      invFun := fun v ↦ ![(v 0 + v 1) / 2, (v 0 - v 1) / 2]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp <;> ring }
  let b₁ : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) := b₀.map eP
  have hM_b₁ : LinearMap.toMatrix b₁ b₁ M.mulVecLin = Mstar := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [b₁, b₀, eP, M, Mstar, LinearMap.toMatrix_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.tridiagonalMatrix_apply]
  have hMs_b₁ : LinearMap.toMatrix b₁ b₁ Mstar.mulVecLin = M := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [b₁, b₀, eP, M, Mstar, LinearMap.toMatrix_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.tridiagonalMatrix_apply]; norm_num
  have hb₁ : IsLeonardBasis Mstar.mulVecLin M.mulVecLin b₁ := by
    rw [isLeonardBasis_def, hMs_b₁, hM_b₁, Matrix.isIrredTridiagonal_tridiagonalMatrix_iff]
    exact ⟨Matrix.isDiag_diagonal _, fun _ _ ↦ one_ne_zero, fun _ _ ↦ one_ne_zero⟩
  have hb₀ : IsLeonardBasis M.mulVecLin Mstar.mulVecLin b₀ := by
    rw [isLeonardBasis_def, LinearMap.toMatrix_eq_toMatrix', Matrix.toMatrix'_mulVecLin,
      Matrix.toMatrix'_mulVecLin, Matrix.isIrredTridiagonal_tridiagonalMatrix_iff]
    exact ⟨Matrix.isDiag_diagonal _, fun _ _ ↦ one_ne_zero, fun _ _ ↦ one_ne_zero⟩
  have hLP : FormsLeonardPair M.mulVecLin Mstar.mulVecLin :=
    formsLeonardPair_iff_exists_isLeonardBasis.mpr ⟨1, ⟨b₁, hb₁⟩, ⟨b₀, hb₀⟩⟩
  obtain ⟨Φ', hA, hAs⟩ := hLP.exists_leonardSys_of_finrank_eq (d := 1) (by simp)
  have hb₁' : IsLeonardBasis Φ'.Astar Φ'.A b₁ := by rwa [hA, hAs]
  have hdiag0 : ∀ i : Fin 2, LinearMap.toMatrix b₁ b₁ Φ'.A i i = 0 := fun i ↦ by
    rw [hA, hM_b₁]; fin_cases i <;> simp [Mstar, Matrix.tridiagonalMatrix_apply]
  have hBip : Φ'.IsBipartite := by
    rcases Φ'.toMatrix_A_of_isLeonardBasis hb₁' with ⟨hd, -⟩ | ⟨hd, -⟩
    · intro i; rw [← hd i, hdiag0 i]
    · intro i; simpa using (hd (Fin.rev i)).symm.trans (hdiag0 (Fin.rev i))
  exact ⟨Φ', hBip, FormsLeonardPair.isBipartite_iff.mpr ⟨1, Φ', rfl, rfl, hBip⟩,
    Φ'.interB_ne_zero 0, Φ'.interC_ne_zero 0, Φ'.interX_ne_zero 0⟩

/-- Concrete negative witness on `Fin 2 → ℚ`: a non-bipartite Leonard system of diameter `1`. -/
theorem exists_not_isBipartite_fin_two :
    ∃ Φ : LeonardSys ℚ (Fin 2 → ℚ) 1, ¬ Φ.IsBipartite ∧ ¬ Φ.formsLeonardPair.IsBipartite := by
  obtain ⟨Φ₀, hBip, -, -, -, -⟩ := exists_isBipartite_fin_two
  let Φ := Φ₀.affine 1 1 1 0 one_ne_zero one_ne_zero
  have hnb : ¬ Φ.IsBipartite := fun h ↦ by
    have h0 := h 0
    rw [Φ₀.affine_interA 1 1 1 0 one_ne_zero one_ne_zero 0, hBip 0, mul_zero, zero_add] at h0
    exact one_ne_zero h0
  exact ⟨Φ, hnb, fun hLP ↦ hnb <|
    (FormsLeonardPair.isBipartite_iff_forall Φ.formsLeonardPair).mp hLP 1 Φ rfl rfl⟩
end Witnesses

end LeonardSys

end Module.End
