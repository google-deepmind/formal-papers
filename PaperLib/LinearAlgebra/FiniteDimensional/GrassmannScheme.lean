module

public import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
public import PaperLib.LinearAlgebra.Grassmannian.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.FieldTheory.Finiteness

/-!
# The Grassmann Scheme: Incidence Operators, Harmonic Decomposition, and $q$-Kneser Eigenvalues

This module develops the real Hilbert-space and spectral foundations of the Grassmann ($q$-Johnson)
association scheme on the $k$-dimensional subspaces of a finite-dimensional vector space $V$ over a
finite division ring $F$ of cardinality $q = |F|$, paralleling the Boolean Johnson scheme in
`PaperLib.Combinatorics.SetFamily.JohnsonSpace`:

- **$q$-Möbius orthogonality and $q$-Newton interpolation**: the alternating $q$-binomial sum
  $\sum_{r = 0}^d (-1)^r q^{\binom{r}{2}} \binom{d}{r}_q = \delta_{d, 0}$ over any commutative ring
  (`GrassmannScheme.qMobiusSum`, `GrassmannScheme.qMobiusSum_eq_ite`), its subspace-lattice
  specialization (`GrassmannScheme.sum_subspace_qMobius_eq_ite`), unitriangular $q$-Newton
  interpolation (`GrassmannScheme.exists_qBinom_interp`), diagonal monotonicity
  (`GrassmannScheme.qBinom_le_add_add`), and simultaneous index-step absorption
  (`GrassmannScheme.qBinom_succ_succ_mul_pow_sub_one`).
- **Grassmannians, Euclidean spaces, and incidence operators**: the cardinality
  `GrassmannScheme.card_grassmannian` of the canonical subspace Grassmannian `Grassmannian F j V`,
  the real Euclidean space `GrassmannScheme.Space F V j`, family indicators
  `GrassmannScheme.sliceIndicator`, general kernel operators `GrassmannScheme.kernelOp`, the
  downward and upward subspace inclusion operators `GrassmannScheme.inclOp` ($W_{j, k}$) and
  `GrassmannScheme.inclOpAdj` ($W_{j, k}^{\top}$) with adjointness and $q$-binomial composition
  laws, and the trivial-intersection ($q$-Kneser) incidence operator `GrassmannScheme.disjOp`
  ($\overline{W}_{s, k}$).
- **Orthogonal harmonic decomposition**: the nested inclusion subspaces
  `GrassmannScheme.inclSubspace` ($U_{k, i} = \mathrm{im}(W_{i, k}^{\top})$) and pairwise orthogonal
  harmonic subspaces `GrassmannScheme.harmonicSubspace` ($V_{k, i}$), constant and line-weight
  characterizations of $U_{k, 0}$ and $U_{k, 1}$, orthogonal Parseval decomposition on
  $\mathcal{H}_k$, projection norm onto $V_{k, 0}$, and the exact harmonic image characterization
  $V_{k, i} = W_{i, k}^{\top}(\ker W_{i - 1, i})$ (`GrassmannScheme.harmonicSubspace_eq_map_ker`).
- **Spectral action of the $q$-Kneser operator**: quotient-space enumeration of $k$-subspaces
  containing $T$ and disjoint from $S$ (`GrassmannScheme.card_le_and_finrank_eq_and_disjoint`), the
  operator intertwining identity (`GrassmannScheme.disjOp_comp_inclOpAdj`), $q$-Möbius evaluation on
  $\ker W_{i - 1, i}$ (`GrassmannScheme.disjOp_eq_smul_inclOpAdj_of_mem_ker`), the exact eigenvalues
  $\lambda_i(q, n, k) = (-1)^i q^{k(k - i) + \binom{i}{2}} \binom{n - k - i}{k - i}_q$ on $V_{k, i}$
  (`GrassmannScheme.disjOp_self_eq_smul_of_mem_harmonicSubspace`), strict dominance of the minimum
  eigenvalue $\lambda_1 < \lambda_i$ for all $2 \le i \le k$ whenever $2k \le n$
  (`GrassmannScheme.kneserEigenvalue_one_lt_of_two_le`), and the Hoffman ratio identity
  (`GrassmannScheme.kneserEigenvalue_zero_sub_one_mul`).

## Main declarations

- `GrassmannScheme.qMobiusSum`, `GrassmannScheme.qMobiusSum_eq_ite`,
  `GrassmannScheme.sum_subspace_qMobius_eq_ite`, `GrassmannScheme.exists_qBinom_interp`,
  `GrassmannScheme.qBinom_le_add_add`, `GrassmannScheme.qBinom_succ_succ_mul_pow_sub_one`:
  $q$-binomial Möbius, interpolation, monotonicity, and step-absorption identities.
- `GrassmannScheme.card_grassmannian`, `GrassmannScheme.Space`, `GrassmannScheme.sliceIndicator`,
  `GrassmannScheme.kernelOp`, `GrassmannScheme.inclOp`, `GrassmannScheme.inclOpAdj`,
  `GrassmannScheme.disjOp`: Grassmannian cardinality, Euclidean spaces, and incidence operators.
- `GrassmannScheme.inclSubspace`, `GrassmannScheme.harmonicSubspace`,
  `GrassmannScheme.exists_harmonic_decomp`, `GrassmannScheme.norm_sq_harmonic_zero`,
  `GrassmannScheme.harmonicSubspace_eq_map_ker`: inclusion and harmonic subspaces, orthogonal
  decomposition, and harmonic kernel-image characterization.
- `GrassmannScheme.kneserEigenvalue`, `GrassmannScheme.disjOp_comp_inclOpAdj`,
  `GrassmannScheme.disjOp_eq_smul_inclOpAdj_of_mem_ker`,
  `GrassmannScheme.disjOp_self_eq_smul_of_mem_harmonicSubspace`,
  `GrassmannScheme.kneserEigenvalue_one_lt_of_two_le`,
  `GrassmannScheme.kneserEigenvalue_zero_sub_one_mul`: $q$-Kneser eigenvalues, spectral action on
  $V_{k, i}$, strict minimum-eigenvalue bound, and Hoffman ratio identity.

## References

* Yunjing Shan, Junling Zhou, *On cover-free families of finite vector spaces*, arXiv:2407.20614
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace GrassmannScheme

/-! ### 1. $q$-Möbius orthogonality, $q$-Newton interpolation, and $q$-binomial identities -/

section QBinomIdentities

@[norm_cast]
private lemma natCast_qBinom {R : Type*} [Semiring R] (q n r : ℕ) :
    ((qBinom q n r : ℕ) : R) = qBinom (q : R) n r :=
  RingHom.map_qBinom (Nat.castRingHom R) q n r

private lemma pos_qBinom_real (q : ℕ) {n r : ℕ} (hr : r ≤ n) :
    (0 : ℝ) < qBinom (q : ℝ) n r := by
  rw [← natCast_qBinom]
  exact_mod_cast Nat.qBinom_pos q hr

/-- The alternating $q$-Möbius sum $\sum_{r = 0}^d (-1)^r q^{\binom{r}{2}} \binom{d}{r}_q$ over a
commutative ring $R$. -/
def qMobiusSum {R : Type*} [CommRing R] (q : R) (d : ℕ) : R :=
  ∑ r ∈ Finset.range (d + 1), (-1 : R) ^ r * q ^ r.choose 2 * qBinom q d r

/-- Definitional unfolding of `GrassmannScheme.qMobiusSum`. -/
theorem qMobiusSum_def {R : Type*} [CommRing R] (q : R) (d : ℕ) :
    qMobiusSum q d =
      ∑ r ∈ Finset.range (d + 1), (-1 : R) ^ r * q ^ r.choose 2 * qBinom q d r :=
  rfl

/-- At $d = 0$, the $q$-Möbius sum evaluates to $1$. -/
@[grind =]
theorem qMobiusSum_zero {R : Type*} [CommRing R] (q : R) : qMobiusSum q 0 = 1 := by
  simp [qMobiusSum_def]

/-- For every integer $d \ge 1$ and any element $q$ of a commutative ring $R$,
$\sum_{r = 0}^d (-1)^r q^{\binom{r}{2}} \binom{d}{r}_q = 0$. -/
theorem qMobiusSum_eq_zero_of_pos {R : Type*} [CommRing R] (q : R) {d : ℕ} (hd : 0 < d) :
    qMobiusSum q d = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [qMobiusSum_def, Finset.sum_range_succ']
  have h0 : (-1 : R) ^ 0 * q ^ Nat.choose 0 2 * qBinom q (m + 1) 0 = 1 := by simp
  rw [h0]
  let A : ℕ → R := fun u ↦ (-1 : R) ^ u * q ^ (u + 1).choose 2 * qBinom q m u
  have hterm (u : ℕ) :
      (-1 : R) ^ (u + 1) * q ^ (u + 1).choose 2 * qBinom q (m + 1) (u + 1) =
        A (u + 1) - A u := by
    have hch : (u + 2).choose 2 = (u + 1).choose 2 + (u + 1) := by
      rw [show u + 2 = (u + 1) + 1 from rfl, Nat.choose_succ_succ, Nat.choose_one_right]; ring
    dsimp only [A]
    rw [qBinom_succ_succ, hch, pow_add, pow_succ (-1 : R)]
    ring
  simp_rw [hterm]
  rw [Finset.sum_range_sub (f := A) (m + 1)]
  dsimp only [A]
  have hAm1 : qBinom q m (m + 1) = 0 := qBinom_eq_zero_of_lt q (Nat.lt_succ_self m)
  have hA0 : (-1 : R) ^ 0 * q ^ Nat.choose 1 2 * qBinom q m 0 = 1 := by simp
  rw [hAm1, mul_zero, hA0]
  ring

/-- Kronecker-delta evaluation of `GrassmannScheme.qMobiusSum` over any commutative ring $R$. -/
@[simp]
theorem qMobiusSum_eq_ite {R : Type*} [CommRing R] (q : R) (d : ℕ) :
    qMobiusSum q d = if d = 0 then 1 else 0 := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [qMobiusSum_zero]
  · simp [hd, qMobiusSum_eq_zero_of_pos q (Nat.pos_of_ne_zero hd)]

/-- Subspace-lattice $q$-Möbius orthogonality: in a finite vector space $V$ over a finite division
ring $F$ of cardinality $q = |F|$, summing $(-1)^{\dim_F R} q^{\binom{\dim_F R}{2}}$ over all
subspaces $R \le U$ yields $1$ if $U = \bot$ and $0$ otherwise. -/
theorem sum_subspace_qMobius_eq_ite {F V : Type*} [DivisionRing F] [Fintype F]
    [AddCommGroup V] [Module F V] [Fintype V] (U : Submodule F V)
    [DecidablePred fun R : Submodule F V ↦ R ≤ U] :
    (∑ R ∈ Finset.univ.filter (fun R : Submodule F V ↦ R ≤ U),
      (-1 : ℝ) ^ (Module.finrank F R) * (Fintype.card F : ℝ) ^ (Module.finrank F R).choose 2) =
      if U = ⊥ then 1 else 0 := by
  classical
  rw [Finset.filter_congr_decidable]
  set d := Module.finrank F U
  have hpart : Finset.univ.filter (fun R : Submodule F V ↦ R ≤ U) =
      (Finset.range (d + 1)).biUnion
        (fun r ↦ Finset.univ.filter (fun R : Submodule F V ↦ R ≤ U ∧ Module.finrank F R = r)) := by
    ext R
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    exact ⟨fun hRU ↦ ⟨Module.finrank F R, Nat.lt_succ_of_le (Submodule.finrank_mono hRU),
      hRU, rfl⟩, fun ⟨_, _, hRU, _⟩ ↦ hRU⟩
  have hdisj : (↑(Finset.range (d + 1)) : Set ℕ).PairwiseDisjoint
      (fun r ↦ Finset.univ.filter (fun R : Submodule F V ↦ R ≤ U ∧ Module.finrank F R = r)) := by
    intro r₁ _ r₂ _ hne
    refine Finset.disjoint_left.mpr fun R hR₁ hR₂ ↦ hne ?_
    exact (Finset.mem_filter.mp hR₁).2.2.symm.trans (Finset.mem_filter.mp hR₂).2.2
  rw [hpart, Finset.sum_biUnion hdisj]
  have hinner (r : ℕ) :
      ∑ R ∈ Finset.univ.filter (fun R : Submodule F V ↦ R ≤ U ∧ Module.finrank F R = r),
          (-1 : ℝ) ^ (Module.finrank F R) * (Fintype.card F : ℝ) ^ (Module.finrank F R).choose 2 =
        (-1 : ℝ) ^ r * (Fintype.card F : ℝ) ^ r.choose 2 *
          qBinom (Fintype.card F : ℝ) d r := by
    have hconst :
        ∑ R ∈ Finset.univ.filter (fun R : Submodule F V ↦ R ≤ U ∧ Module.finrank F R = r),
          (-1 : ℝ) ^ (Module.finrank F R) * (Fintype.card F : ℝ) ^ (Module.finrank F R).choose 2 =
        ∑ _R ∈ Finset.univ.filter (fun R : Submodule F V ↦ R ≤ U ∧ Module.finrank F R = r),
          ((-1 : ℝ) ^ r * (Fintype.card F : ℝ) ^ r.choose 2) :=
      Finset.sum_congr rfl fun R hR ↦ by rw [(Finset.mem_filter.mp hR).2.2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, Submodule.card_le_and_finrank_eq U r,
      natCast_qBinom]
    dsimp only [d]
    ring
  simp_rw [hinner]
  rw [← qMobiusSum_def, qMobiusSum_eq_ite]
  have hd0 : d = 0 ↔ U = ⊥ := Submodule.finrank_eq_zero
  by_cases hU : U = ⊥ <;> simp [hd0, hU]

/-- Unitriangular $q$-Newton interpolation over any commutative ring $R$: for every $q \in R$,
$f : \mathbb{N} \to R$, and $i \in \mathbb{N}$, there exist coefficients $c : \mathbb{N} \to R$ such
that $f(u) = \sum_{m = 0}^{i - 1} c(m) \binom{u}{m}_q$ for all $u < i$. -/
theorem exists_qBinom_interp {R : Type*} [CommRing R] (q : R) (f : ℕ → R) (i : ℕ) :
    ∃ c : ℕ → R, ∀ u < i, f u = ∑ m ∈ Finset.range i, c m * qBinom q u m := by
  induction i with
  | zero => exact ⟨fun _ ↦ 0, fun _ hu ↦ absurd hu (Nat.not_lt_zero _)⟩
  | succ i ih =>
    obtain ⟨c₀, hc₀⟩ := ih
    let c : ℕ → R := fun m ↦
      if m = i then f i - ∑ j ∈ Finset.range i, c₀ j * qBinom q i j else c₀ m
    refine ⟨c, fun u hu ↦ ?_⟩
    rw [Finset.sum_range_succ]
    have hci : c i = f i - ∑ j ∈ Finset.range i, c₀ j * qBinom q i j := by simp [c]
    have hsum : ∑ x ∈ Finset.range i, c x * qBinom q u x =
        ∑ x ∈ Finset.range i, c₀ x * qBinom q u x :=
      Finset.sum_congr rfl fun x hx ↦ by simp [c, (Finset.mem_range.mp hx).ne]
    rw [hci, hsum]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hu) with hlt | rfl
    · rw [qBinom_eq_zero_of_lt q hlt, mul_zero, add_zero]
      exact hc₀ u hlt
    · rw [qBinom_self, mul_one, add_sub_cancel]

/-- Diagonal step monotonicity of natural-number Gaussian $q$-binomial coefficients:
$\binom{a}{b}_q \le \binom{a + 1}{b + 1}_q$. -/
theorem qBinom_le_succ_succ (q a b : ℕ) : qBinom q a b ≤ qBinom q (a + 1) (b + 1) := by
  rw [qBinom_succ_succ]
  exact Nat.le_add_left _ _

/-- Iterated diagonal monotonicity of natural-number Gaussian $q$-binomial coefficients:
$\binom{a}{b}_q \le \binom{a + d}{b + d}_q$ for all $q, a, b, d \in \mathbb{N}$. -/
theorem qBinom_le_add_add (q a b d : ℕ) : qBinom q a b ≤ qBinom q (a + d) (b + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, ← add_assoc]
    exact ih.trans (qBinom_le_succ_succ q (a + d) (b + d))

/-- Simultaneous index-step absorption for natural-number Gaussian $q$-binomial coefficients:
whenever $b \le a$, $\binom{a + 1}{b + 1}_q (q^{b + 1} - 1) = \binom{a}{b}_q (q^{a + 1} - 1)$. -/
theorem qBinom_succ_succ_mul_pow_sub_one (q : ℕ) {a b : ℕ} (hba : b ≤ a) :
    qBinom q (a + 1) (b + 1) * (q ^ (b + 1) - 1) = qBinom q a b * (q ^ (a + 1) - 1) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp [zero_pow (Nat.succ_ne_zero _)]
  · have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq0
    have hb1 : 1 ≤ q ^ (b + 1) := Nat.one_le_pow (b + 1) q hq1
    have hab1 : 1 ≤ q ^ (a - b) := Nat.one_le_pow (a - b) q hq1
    have hpow : q ^ (b + 1) * q ^ (a - b) = q ^ (a + 1) := by
      rw [← pow_add, show b + 1 + (a - b) = a + 1 by omega]
    have hle_pow : q ^ (b + 1) ≤ q ^ (a + 1) := by
      rw [← hpow]
      exact Nat.le_mul_of_pos_right _ hab1
    calc qBinom q (a + 1) (b + 1) * (q ^ (b + 1) - 1)
        = q ^ (b + 1) * (qBinom q a (b + 1) * (q ^ (b + 1) - 1)) +
            qBinom q a b * (q ^ (b + 1) - 1) := by rw [qBinom_succ_succ, add_mul, mul_assoc]
      _ = q ^ (b + 1) * (qBinom q a b * (q ^ (a - b) - 1)) +
            qBinom q a b * (q ^ (b + 1) - 1) := by rw [qBinom_mul_pow_sub_one]
      _ = qBinom q a b * (q ^ (b + 1) * (q ^ (a - b) - 1) + (q ^ (b + 1) - 1)) := by ring
      _ = qBinom q a b * (q ^ (a + 1) - 1) := by
          congr 1
          rw [Nat.mul_sub_left_distrib, mul_one, hpow]
          omega

end QBinomIdentities

/-! ### 2. Grassmannians, Euclidean function spaces, and incidence operators -/

section GrassmannianCard

private def mkGrassmannian {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]
    [Finite V] {j : ℕ} (U : Submodule F V) (h : Module.finrank F U = j) : Grassmannian F j V :=
  ⟨U, ⟨Module.Finite.of_finite, h⟩⟩

@[simp]
private lemma mkGrassmannian_submodule {F V : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [Finite V] {j : ℕ} (U : Submodule F V) (h : Module.finrank F U = j) :
    (mkGrassmannian U h).submodule = U :=
  rfl

/-- Over a finite division ring $F$ of cardinality $q = |F|$ and a finite vector space $V$, the
cardinality of the canonical subspace Grassmannian `Grassmannian F j V` is
$\binom{\dim_F V}{j}_q$. -/
theorem card_grassmannian {F V : Type*} [DivisionRing F] [Fintype F] [AddCommGroup V]
    [Module F V] [Fintype V] (j : ℕ) :
    Fintype.card (Grassmannian F j V) = qBinom (Fintype.card F) (Module.finrank F V) j := by
  classical
  rw [← Finset.card_univ, ← Submodule.card_finrank_eq (F := F) (V := V) j]
  exact Finset.card_bij (fun S _ ↦ S.submodule)
    (fun S _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, S.finrank_submodule⟩)
    (fun _ _ _ _ h ↦ Grassmannian.ext h)
    (fun b hb ↦ ⟨mkGrassmannian b (Finset.mem_filter.mp hb).2, Finset.mem_univ _, rfl⟩)

end GrassmannianCard

/-- The real Euclidean space $\mathbb{R}^{\mathrm{Gr}_F(j, V)}$ of real-valued functions on the
$j$-th subspace Grassmannian `Grassmannian F j V`, endowed with the standard $\ell^2$ inner
product. -/
abbrev Space (F V : Type*) [DivisionRing F] [AddCommGroup V] [Module F V] (j : ℕ) : Type _ :=
  EuclideanSpace ℝ (Grassmannian F j V)

section Operators

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

/-- Indicator vector in `GrassmannScheme.Space F V k` of a finite family $\mathcal{F}$ of subspaces,
defined via `Set.indicator` without `Decidable` assumptions. -/
noncomputable def sliceIndicator (ℱ : Finset (Submodule F V)) (k : ℕ) : Space F V k :=
  WithLp.toLp 2 fun A : Grassmannian F k V ↦ (ℱ : Set (Submodule F V)).indicator 1 A.submodule

/-- Definitional unfolding of `GrassmannScheme.sliceIndicator`. -/
theorem sliceIndicator_def (ℱ : Finset (Submodule F V)) (k : ℕ) :
    sliceIndicator ℱ k =
      WithLp.toLp 2
        fun A : Grassmannian F k V ↦ (ℱ : Set (Submodule F V)).indicator 1 A.submodule :=
  rfl

@[simp, grind =]
theorem sliceIndicator_apply (ℱ : Finset (Submodule F V)) (k : ℕ) (A : Grassmannian F k V) :
    sliceIndicator ℱ k A = (ℱ : Set (Submodule F V)).indicator 1 A.submodule := rfl

/-- Evaluation of `GrassmannScheme.sliceIndicator` at a subspace belonging to $\mathcal{F}$. -/
theorem sliceIndicator_apply_of_mem {ℱ : Finset (Submodule F V)} {k : ℕ}
    {A : Grassmannian F k V} (h : A.submodule ∈ ℱ) : sliceIndicator ℱ k A = 1 :=
  Set.indicator_of_mem h 1

/-- Evaluation of `GrassmannScheme.sliceIndicator` at a subspace not belonging to $\mathcal{F}$. -/
theorem sliceIndicator_apply_of_notMem {ℱ : Finset (Submodule F V)} {k : ℕ}
    {A : Grassmannian F k V} (h : A.submodule ∉ ℱ) : sliceIndicator ℱ k A = 0 :=
  Set.indicator_of_notMem h 1

/-- Decidable `if`-expression form of `GrassmannScheme.sliceIndicator`. -/
theorem sliceIndicator_apply_ite (ℱ : Finset (Submodule F V)) (k : ℕ) (A : Grassmannian F k V)
    [Decidable (A.submodule ∈ ℱ)] :
    sliceIndicator ℱ k A = if A.submodule ∈ ℱ then 1 else 0 := by
  by_cases h : A.submodule ∈ ℱ <;> simp [h]

variable [Fintype V]

/-- Explicit coordinate expansion of the Euclidean inner product on
`GrassmannScheme.Space F V j`. -/
theorem inner_space_eq_sum {j : ℕ} (x y : Space F V j) :
    @inner ℝ (Space F V j) _ x y = ∑ S : Grassmannian F j V, x S * y S := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun S _ ↦ by simp [mul_comm]

/-- Explicit coordinate expansion of the squared norm on `GrassmannScheme.Space F V j`. -/
theorem norm_sq_space_eq_sum {j : ℕ} (x : Space F V j) :
    ‖x‖ ^ 2 = ∑ S : Grassmannian F j V, (x S) ^ 2 := by
  rw [@norm_sq_eq_re_inner ℝ (Space F V j), inner_space_eq_sum]
  simp [sq]

/-- For a $k$-uniform finite family $\mathcal{F}$ of subspaces, the coordinate sum of
`sliceIndicator ℱ k` equals `#ℱ`. -/
theorem sum_sliceIndicator_eq_card {ℱ : Finset (Submodule F V)} {k : ℕ}
    (hsz : ∀ ⦃A⦄, A ∈ ℱ → Module.finrank F A = k) :
    (∑ A : Grassmannian F k V, sliceIndicator ℱ k A) = (#ℱ : ℝ) := by
  classical
  simp_rw [sliceIndicator_apply_ite]
  rw [Finset.sum_boole]
  congr 1
  exact Finset.card_bij (fun A _ ↦ A.submodule)
    (fun A hA ↦ (Finset.mem_filter.mp hA).2)
    (fun _ _ _ _ h ↦ Grassmannian.ext h)
    (fun B hB ↦ ⟨mkGrassmannian B (hsz hB), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩, rfl⟩)

/-- For a $k$-uniform finite family $\mathcal{F}$ of subspaces, the squared $\ell^2$ norm of
`sliceIndicator ℱ k` equals `#ℱ`. -/
theorem norm_sq_sliceIndicator_eq_card {ℱ : Finset (Submodule F V)} {k : ℕ}
    (hsz : ∀ ⦃A⦄, A ∈ ℱ → Module.finrank F A = k) :
    ‖sliceIndicator ℱ k‖ ^ 2 = (#ℱ : ℝ) := by
  classical
  rw [norm_sq_space_eq_sum, ← sum_sliceIndicator_eq_card hsz]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [sliceIndicator_apply_ite]
  split_ifs <;> ring

/-- Linear operator `Space F V k →ₗ[ℝ] Space F V j` defined by a real kernel $K$. -/
noncomputable def kernelOp {j k : ℕ} (K : Grassmannian F j V → Grassmannian F k V → ℝ) :
    Space F V k →ₗ[ℝ] Space F V j where
  toFun x := WithLp.toLp 2 (fun S ↦ ∑ A : Grassmannian F k V, K S A * x A)
  map_add' x y := by ext S; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by ext S; simp [Finset.mul_sum, mul_left_comm]

/-- Definitional coordinate evaluation of `GrassmannScheme.kernelOp`. -/
@[simp, grind =]
theorem kernelOp_apply {j k : ℕ} (K : Grassmannian F j V → Grassmannian F k V → ℝ)
    (x : Space F V k) (S : Grassmannian F j V) :
    kernelOp K x S = ∑ A : Grassmannian F k V, K S A * x A :=
  rfl

/-- Adjointness of kernel operators under kernel transposition. -/
theorem kernelOp_inner_eq {j k : ℕ} (K : Grassmannian F j V → Grassmannian F k V → ℝ)
    (x : Space F V k) (y : Space F V j) :
    @inner ℝ (Space F V j) _ (kernelOp K x) y =
      @inner ℝ (Space F V k) _ x (kernelOp (fun A S ↦ K S A) y) := by
  rw [inner_space_eq_sum, inner_space_eq_sum]
  simp only [kernelOp_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun A _ ↦ Finset.sum_congr rfl fun S _ ↦ by ring

/-- Downward subspace inclusion operator $W_{j, k} : \mathrm{Space}\,F\,V\,k \to
\mathrm{Space}\,F\,V\,j$, summing $x(A)$ over $k$-subspaces $A \ge S$. -/
noncomputable def inclOp (j k : ℕ) : Space F V k →ₗ[ℝ] Space F V j :=
  kernelOp fun S A ↦ { B : Submodule F V | S.submodule ≤ B }.indicator 1 A.submodule

/-- Definitional unfolding of `GrassmannScheme.inclOp`. -/
theorem inclOp_def (j k : ℕ) :
    inclOp (F := F) (V := V) j k =
      kernelOp fun S A ↦ { B : Submodule F V | S.submodule ≤ B }.indicator 1 A.submodule :=
  rfl

@[simp, grind =]
theorem inclOp_apply (j k : ℕ) (x : Space F V k) (S : Grassmannian F j V) :
    inclOp j k x S =
      ∑ A : Grassmannian F k V,
        { B : Submodule F V | S.submodule ≤ B }.indicator 1 A.submodule * x A :=
  rfl

/-- Filtered-sum evaluation of the downward inclusion operator `GrassmannScheme.inclOp`. -/
theorem inclOp_apply_filter (j k : ℕ) (x : Space F V k) (S : Grassmannian F j V)
    [DecidablePred fun A : Grassmannian F k V ↦ S.submodule ≤ A.submodule] :
    inclOp j k x S =
      ∑ A ∈ Finset.univ.filter (fun A : Grassmannian F k V ↦ S.submodule ≤ A.submodule), x A := by
  rw [inclOp_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun A _ ↦ by by_cases h : S.submodule ≤ A.submodule <;> simp [h]

/-- Upward subspace inclusion operator $W_{j, k}^{\top} : \mathrm{Space}\,F\,V\,j \to
\mathrm{Space}\,F\,V\,k$, summing $y(S)$ over $j$-subspaces $S \le A$. -/
noncomputable def inclOpAdj (j k : ℕ) : Space F V j →ₗ[ℝ] Space F V k :=
  kernelOp fun A S ↦ { B : Submodule F V | S.submodule ≤ B }.indicator 1 A.submodule

/-- Definitional unfolding of `GrassmannScheme.inclOpAdj`. -/
theorem inclOpAdj_def (j k : ℕ) :
    inclOpAdj (F := F) (V := V) j k =
      kernelOp fun A S ↦ { B : Submodule F V | S.submodule ≤ B }.indicator 1 A.submodule := rfl

@[simp, grind =]
theorem inclOpAdj_apply (j k : ℕ) (y : Space F V j) (A : Grassmannian F k V) :
    inclOpAdj j k y A =
      ∑ S : Grassmannian F j V,
        { B : Submodule F V | S.submodule ≤ B }.indicator 1 A.submodule * y S :=
  rfl

/-- Filtered-sum evaluation of the upward inclusion operator `GrassmannScheme.inclOpAdj`. -/
theorem inclOpAdj_apply_filter (j k : ℕ) (y : Space F V j) (A : Grassmannian F k V)
    [DecidablePred fun S : Grassmannian F j V ↦ S.submodule ≤ A.submodule] :
    inclOpAdj j k y A =
      ∑ S ∈ Finset.univ.filter (fun S : Grassmannian F j V ↦ S.submodule ≤ A.submodule), y S := by
  rw [inclOpAdj_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun S _ ↦ by by_cases h : S.submodule ≤ A.submodule <;> simp [h]

/-- Mutual adjointness of `inclOp` and `inclOpAdj` with respect to the Euclidean inner product. -/
theorem inclOp_inner_eq (j k : ℕ) (x : Space F V k) (y : Space F V j) :
    @inner ℝ (Space F V j) _ (inclOp j k x) y = @inner ℝ (Space F V k) _ x (inclOpAdj j k y) :=
  kernelOp_inner_eq _ x y

/-- On the diagonal $j = k$, `inclOp k k` is the identity operator. -/
@[simp, grind =]
theorem inclOp_self (k : ℕ) : inclOp (F := F) (V := V) k k = LinearMap.id := by
  classical
  ext x S
  rw [inclOp_apply_filter, LinearMap.id_apply]
  have hflt :
      Finset.univ.filter (fun A : Grassmannian F k V ↦ S.submodule ≤ A.submodule) = {S} := by
    ext A
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hle ↦ Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq hle
      (S.finrank_submodule.trans A.finrank_submodule.symm)).symm, fun h ↦ h ▸ le_rfl⟩
  rw [hflt, Finset.sum_singleton]

/-- On the diagonal $j = k$, `inclOpAdj k k` is the identity operator. -/
@[simp, grind =]
theorem inclOpAdj_self (k : ℕ) : inclOpAdj (F := F) (V := V) k k = LinearMap.id := by
  classical
  ext y A
  rw [inclOpAdj_apply_filter, LinearMap.id_apply]
  have hflt :
      Finset.univ.filter (fun S : Grassmannian F k V ↦ S.submodule ≤ A.submodule) = {A} := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hle ↦ Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq hle
      (S.finrank_submodule.trans A.finrank_submodule.symm)), fun h ↦ h ▸ le_rfl⟩
  rw [hflt, Finset.sum_singleton]

/-- Trivial-intersection ($q$-Kneser) incidence operator $\overline{W}_{s, k} :
\mathrm{Space}\,F\,V\,k \to \mathrm{Space}\,F\,V\,s$, summing $x(B)$ over $k$-subspaces $B$
satisfying $S \sqcap B = \bot$ (`Disjoint S B`). -/
noncomputable def disjOp (s k : ℕ) : Space F V k →ₗ[ℝ] Space F V s :=
  kernelOp fun S B ↦ { U : Submodule F V | Disjoint S.submodule U }.indicator 1 B.submodule

/-- Definitional unfolding of `GrassmannScheme.disjOp`. -/
theorem disjOp_def (s k : ℕ) :
    disjOp (F := F) (V := V) s k =
      kernelOp fun S B ↦ { U : Submodule F V | Disjoint S.submodule U }.indicator 1 B.submodule :=
  rfl

@[simp, grind =]
theorem disjOp_apply (s k : ℕ) (x : Space F V k) (S : Grassmannian F s V) :
    disjOp s k x S =
      ∑ B : Grassmannian F k V,
        { U : Submodule F V | Disjoint S.submodule U }.indicator 1 B.submodule * x B := rfl

/-- Filtered-sum evaluation of the $q$-Kneser incidence operator `GrassmannScheme.disjOp`. -/
theorem disjOp_apply_filter (s k : ℕ) (x : Space F V k) (S : Grassmannian F s V)
    [DecidablePred fun B : Grassmannian F k V ↦ Disjoint S.submodule B.submodule] :
    disjOp s k x S =
      ∑ B ∈ Finset.univ.filter
        (fun B : Grassmannian F k V ↦ Disjoint S.submodule B.submodule), x B := by
  rw [disjOp_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun B _ ↦ by
    by_cases h : Disjoint S.submodule B.submodule <;> simp [h]

/-- Self-adjointness of the $q$-Kneser operator `disjOp k k` on `GrassmannScheme.Space F V k`. -/
theorem disjOp_self_inner_symm (k : ℕ) (x y : Space F V k) :
    @inner ℝ (Space F V k) _ (disjOp k k x) y = @inner ℝ (Space F V k) _ x (disjOp k k y) := by
  classical
  simp only [inner_space_eq_sum, disjOp_apply_filter, Finset.sum_mul, Finset.mul_sum]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun B _ ↦ Finset.sum_congr rfl fun S _ ↦ by
    by_cases h : Disjoint S.submodule B.submodule
    · simp [h, h.symm]
    · have h' : ¬ Disjoint B.submodule S.submodule := fun ha ↦ h ha.symm
      simp [h, h']

end Operators

section CompositionLaws

variable {F V : Type*} [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]

private lemma card_interval_slice {j i k : ℕ} (hji : j ≤ i) (S : Grassmannian F j V)
    (A : Grassmannian F k V) (hSA : S.submodule ≤ A.submodule)
    [DecidablePred
      fun T : Grassmannian F i V ↦ S.submodule ≤ T.submodule ∧ T.submodule ≤ A.submodule] :
    (Finset.univ.filter
      (fun T : Grassmannian F i V ↦ S.submodule ≤ T.submodule ∧ T.submodule ≤ A.submodule)).card =
      qBinom (Fintype.card F) (k - j) (i - j) := by
  classical
  rw [Finset.filter_congr_decidable]
  have hcard := Submodule.card_le_and_le_and_finrank_eq hSA (i - j)
  rw [A.finrank_submodule, S.finrank_submodule, Nat.add_sub_of_le hji] at hcard
  rw [← hcard]
  exact Finset.card_bij (fun T _ ↦ T.submodule)
    (fun T hT ↦ by
      have h := (Finset.mem_filter.mp hT).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2, T.finrank_submodule⟩)
    (fun _ _ _ _ h ↦ Grassmannian.ext h)
    (fun b hb ↦ by
      have h := (Finset.mem_filter.mp hb).2
      exact ⟨mkGrassmannian b h.2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2.1⟩, rfl⟩)

/-- Composition law for downward inclusion operators: whenever $j \le i$,
$W_{j, i} \circ W_{i, k} = \binom{k - j}{i - j}_q W_{j, k}$. -/
theorem inclOp_comp_inclOp {j i : ℕ} (hji : j ≤ i) (k : ℕ) :
    (inclOp (F := F) (V := V) j i).comp (inclOp i k) =
      (qBinom (Fintype.card F) (k - j) (i - j) : ℝ) • inclOp j k := by
  classical
  ext x S
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
    inclOp_apply_filter]
  have hswap :
      ∑ T ∈ Finset.univ.filter (fun T : Grassmannian F i V ↦ S.submodule ≤ T.submodule),
        ∑ A ∈ Finset.univ.filter (fun A : Grassmannian F k V ↦ T.submodule ≤ A.submodule), x A =
      ∑ A ∈ Finset.univ.filter (fun A : Grassmannian F k V ↦ S.submodule ≤ A.submodule),
        ∑ _T ∈ Finset.univ.filter
          (fun T : Grassmannian F i V ↦ S.submodule ≤ T.submodule ∧ T.submodule ≤ A.submodule),
            x A := by
    simp_rw [Finset.sum_filter]
    have h1 : ∀ T : Grassmannian F i V,
        (if S.submodule ≤ T.submodule then
          ∑ A : Grassmannian F k V, if T.submodule ≤ A.submodule then x A else 0 else 0) =
        ∑ A : Grassmannian F k V,
          if S.submodule ≤ T.submodule ∧ T.submodule ≤ A.submodule then x A else 0 := by
      intro T
      by_cases hST : S.submodule ≤ T.submodule <;> simp [hST]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    by_cases hSA : S.submodule ≤ A.submodule
    · simp [hSA]
    · simp only [hSA, ↓reduceIte]
      exact Finset.sum_eq_zero fun T _ ↦ by
        have : ¬ (S.submodule ≤ T.submodule ∧ T.submodule ≤ A.submodule) :=
          fun h ↦ hSA (h.1.trans h.2)
        simp [this]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul, card_interval_slice hji S A (Finset.mem_filter.mp hA).2,
    natCast_qBinom]

/-- Composition law for upward inclusion operators: whenever $j \le i$,
$W_{i, k}^{\top} \circ W_{j, i}^{\top} = \binom{k - j}{i - j}_q W_{j, k}^{\top}$. -/
theorem inclOpAdj_comp_inclOpAdj {j i : ℕ} (hji : j ≤ i) (k : ℕ) :
    (inclOpAdj (F := F) (V := V) i k).comp (inclOpAdj j i) =
      (qBinom (Fintype.card F) (k - j) (i - j) : ℝ) • inclOpAdj j k := by
  ext1 y
  refine ext_inner_left ℝ fun x ↦ ?_
  calc @inner ℝ (Space F V k) _ x (inclOpAdj i k (inclOpAdj j i y))
      = @inner ℝ (Space F V j) _ ((inclOp j i).comp (inclOp i k) x) y := by
        rw [LinearMap.comp_apply, ← inclOp_inner_eq, ← inclOp_inner_eq]
    _ = @inner ℝ (Space F V k) _ x
          (((qBinom (Fintype.card F) (k - j) (i - j) : ℝ) • inclOpAdj j k) y) := by
        rw [inclOp_comp_inclOp hji k, LinearMap.smul_apply, LinearMap.smul_apply,
          real_inner_smul_left, inclOp_inner_eq, real_inner_smul_right]

end CompositionLaws

/-! ### 3. Inclusion subspaces, harmonic subspaces, and orthogonal decomposition -/

section SubspaceDefs

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [Fintype V]

/-- The $i$-th inclusion subspace $U_{k, i} = \mathrm{im}(W_{i, k}^{\top}) \le
\mathrm{Space}\,F\,V\,k$. -/
noncomputable def inclSubspace (k i : ℕ) : Submodule ℝ (Space F V k) :=
  LinearMap.range (inclOpAdj (F := F) (V := V) i k)

/-- Definitional unfolding of `GrassmannScheme.inclSubspace`. -/
theorem inclSubspace_def (k i : ℕ) :
    inclSubspace (F := F) (V := V) k i = LinearMap.range (inclOpAdj (F := F) (V := V) i k) :=
  rfl

@[simp, grind =]
theorem mem_inclSubspace_iff {k i : ℕ} {v : Space F V k} :
    v ∈ inclSubspace (F := F) (V := V) k i ↔ ∃ y : Space F V i, inclOpAdj i k y = v :=
  LinearMap.mem_range

/-- Orthogonal complement duality $U_{k, i}^{\perp} = \ker(W_{i, k})$. -/
theorem orthogonal_inclSubspace_eq_ker (k i : ℕ) :
    (inclSubspace (F := F) (V := V) k i)ᗮ = LinearMap.ker (inclOp i k) := by
  ext v; rw [Submodule.mem_orthogonal, LinearMap.mem_ker]
  refine ⟨fun h ↦ ext_inner_right ℝ fun y ↦ ?_, fun hv u ⟨y, hy⟩ ↦ ?_⟩
  · rw [inner_zero_left, inclOp_inner_eq, real_inner_comm]
    exact h (inclOpAdj i k y) ⟨y, rfl⟩
  · rw [← hy, real_inner_comm, ← inclOp_inner_eq, hv, inner_zero_left]

/-- At $i = k$, $U_{k, k}$ equals the whole space $\mathrm{Space}\,F\,V\,k$. -/
@[simp, grind =]
theorem inclSubspace_self (k : ℕ) : inclSubspace (F := F) (V := V) k k = ⊤ := by
  rw [inclSubspace_def, inclOpAdj_self, LinearMap.range_id]

/-- Constant-function characterization of $U_{k, 0}$: $v \in U_{k, 0}$ iff $v$ is constant on
`Grassmannian F k V`. -/
theorem mem_inclSubspace_zero_iff {k : ℕ} {v : Space F V k} :
    v ∈ inclSubspace (F := F) (V := V) k 0 ↔ ∃ c : ℝ, ∀ A : Grassmannian F k V, v A = c := by
  classical
  rw [mem_inclSubspace_iff]
  have heq0 (S : Grassmannian F 0 V) : S = Grassmannian.defaultZero F V :=
    @Subsingleton.elim _ Grassmannian.subsingleton_zero S (Grassmannian.defaultZero F V)
  have hbot (A : Grassmannian F k V) :
      Grassmannian.defaultZero F V ∈
        Finset.univ.filter (fun S : Grassmannian F 0 V ↦ S.submodule ≤ A.submodule) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, bot_le⟩
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y (Grassmannian.defaultZero F V), fun A ↦ ?_⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  · rw [← hy, inclOpAdj_apply_filter, Finset.sum_eq_single (Grassmannian.defaultZero F V)]
    · intro S _ hne; exact absurd (heq0 S) hne
    · intro hmem; exact absurd (hbot A) hmem
  · refine ⟨WithLp.toLp 2 (fun _ : Grassmannian F 0 V ↦ c), ?_⟩
    ext A; rw [inclOpAdj_apply_filter, hc A, Finset.sum_eq_single (Grassmannian.defaultZero F V)]
    · intro S _ hne; exact absurd (heq0 S) hne
    · intro hmem; exact absurd (hbot A) hmem

/-- Line-weight characterization of $U_{k, 1}$: $v \in U_{k, 1}$ iff there exists a weight function
$w$ on $1$-dimensional subspaces (`Grassmannian F 1 V`) whose sum over all lines $L \le A$ equals
$v(A)$ for every $A \in \mathrm{Gr}_F(k, V)$. -/
theorem mem_inclSubspace_one_iff {k : ℕ} {v : Space F V k}
    [∀ A : Grassmannian F k V,
      DecidablePred fun L : Grassmannian F 1 V ↦ L.submodule ≤ A.submodule] :
    v ∈ inclSubspace (F := F) (V := V) k 1 ↔
      ∃ w : Grassmannian F 1 V → ℝ, ∀ A : Grassmannian F k V,
        v A =
          ∑ L ∈ Finset.univ.filter (fun L : Grassmannian F 1 V ↦ L.submodule ≤ A.submodule),
            w L := by
  rw [mem_inclSubspace_iff]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨fun L ↦ y L, fun A ↦ by rw [← hy, inclOpAdj_apply_filter]⟩,
    fun ⟨w, hw⟩ ↦ ⟨WithLp.toLp 2 w, by ext A; rw [inclOpAdj_apply_filter, hw A]⟩⟩

/-- The $i$-th harmonic subspace $V_{k, i} \le \mathrm{Space}\,F\,V\,k$, defined by
$V_{k, 0} = U_{k, 0}$ and $V_{k, i + 1} = U_{k, i + 1} \sqcap U_{k, i}^{\perp}$. -/
noncomputable def harmonicSubspace (k : ℕ) : ℕ → Submodule ℝ (Space F V k)
  | 0 => inclSubspace k 0
  | i + 1 => inclSubspace k (i + 1) ⊓ (inclSubspace k i)ᗮ

/-- Definitional characterization of `GrassmannScheme.harmonicSubspace`. -/
theorem harmonicSubspace_def (k i : ℕ) :
    harmonicSubspace (F := F) (V := V) k i =
      match i with
      | 0 => inclSubspace k 0
      | i + 1 => inclSubspace k (i + 1) ⊓ (inclSubspace k i)ᗮ := by
  cases i <;> rfl

@[simp, grind =]
theorem harmonicSubspace_zero (k : ℕ) :
    harmonicSubspace (F := F) (V := V) k 0 = inclSubspace k 0 := rfl

/-- Successor formula $V_{k, i + 1} = U_{k, i + 1} \sqcap U_{k, i}^{\perp}$. -/
theorem harmonicSubspace_succ (k i : ℕ) :
    harmonicSubspace (F := F) (V := V) k (i + 1) =
      inclSubspace k (i + 1) ⊓ (inclSubspace k i)ᗮ := rfl

/-- Inclusion of the $i$-th harmonic subspace $V_{k, i}$ in $U_{k, i}$. -/
theorem harmonicSubspace_le_inclSubspace (k i : ℕ) :
    harmonicSubspace (F := F) (V := V) k i ≤ inclSubspace k i := by
  cases i <;> simp [harmonicSubspace_succ]

/-- For $i \ge 1$, the harmonic subspace $V_{k, i}$ lies in $\ker(W_{i - 1, k})$. -/
theorem harmonicSubspace_le_ker_inclOp {k i : ℕ} (hi : 1 ≤ i) :
    harmonicSubspace (F := F) (V := V) k i ≤ LinearMap.ker (inclOp (i - 1) k) := by
  cases i with
  | zero => omega
  | succ m => simp [harmonicSubspace_succ, ← orthogonal_inclSubspace_eq_ker]

end SubspaceDefs

section HarmonicDecomposition

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V] [Fintype V]

/-- Nesting $U_{k, j} \le U_{k, i}$ whenever $j \le i \le k$. -/
theorem inclSubspace_mono {k j i : ℕ} (hji : j ≤ i) (hik : i ≤ k) :
    inclSubspace (F := F) (V := V) k j ≤ inclSubspace k i := by
  cases nonempty_fintype F; rintro v ⟨y, rfl⟩
  have hpos := pos_qBinom_real (Fintype.card F) (by omega : i - j ≤ k - j)
  refine ⟨(qBinom (Fintype.card F) (k - j) (i - j) : ℝ)⁻¹ • inclOpAdj j i y, ?_⟩
  rw [map_smul, ← LinearMap.comp_apply, inclOpAdj_comp_inclOpAdj hji k,
    LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

/-- Downward kernel monotonicity: whenever $m \le j \le i$, $\ker(W_{j, i}) \le \ker(W_{m, i})$. -/
theorem ker_inclOp_mono {m j i : ℕ} (hmj : m ≤ j) (hji : j ≤ i) :
    LinearMap.ker (inclOp (F := F) (V := V) j i) ≤ LinearMap.ker (inclOp m i) := by
  cases nonempty_fintype F; intro y hy; rw [LinearMap.mem_ker] at hy ⊢
  have hcomp := LinearMap.congr_fun (inclOp_comp_inclOp (F := F) (V := V) hmj i) y
  rw [LinearMap.comp_apply, hy, map_zero, LinearMap.smul_apply] at hcomp
  have hpos := pos_qBinom_real (Fintype.card F) (by omega : j - m ≤ i - m)
  exact (smul_eq_zero.mp hcomp.symm).resolve_left hpos.ne'

/-- Distinct harmonic subspaces $V_{k, i}$ and $V_{k, j}$ ($i < j \le k$) are orthogonal. -/
theorem harmonicSubspace_orthogonal_of_lt {k i j : ℕ} (hij : i < j) (hjk : j ≤ k)
    {u v : Space F V k} (hu : u ∈ harmonicSubspace k i) (hv : v ∈ harmonicSubspace k j) :
    @inner ℝ (Space F V k) _ u v = 0 := by
  cases j with
  | zero => omega
  | succ m =>
    exact (Submodule.mem_orthogonal _ _).mp hv.2 u
      (inclSubspace_mono (by omega : i ≤ m) (by omega : m ≤ k)
        (harmonicSubspace_le_inclSubspace k i hu))

/-- Pairwise orthogonality of the harmonic subspaces $V_{k, i}$ ($0 \le i \le k$). -/
theorem harmonicSubspace_orthogonal {k i j : ℕ} (hik : i ≤ k) (hjk : j ≤ k) (hne : i ≠ j)
    {u v : Space F V k} (hu : u ∈ harmonicSubspace k i) (hv : v ∈ harmonicSubspace k j) :
    @inner ℝ (Space F V k) _ u v = 0 := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact harmonicSubspace_orthogonal_of_lt hlt hjk hu hv
  · rw [real_inner_comm]; exact harmonicSubspace_orthogonal_of_lt hgt hik hv hu

/-- Every vector $v \in U_{k, m}$ ($m \le k$) decomposes into harmonic components
$v = \sum_{i = 0}^m f_i$ with $f_i \in V_{k, i}$. -/
theorem exists_harmonic_sum_of_mem_inclSubspace {k m : ℕ} (hmk : m ≤ k) {v : Space F V k}
    (hv : v ∈ inclSubspace k m) :
    ∃ f : ℕ → Space F V k,
      (∀ i ≤ m, f i ∈ harmonicSubspace k i) ∧ v = ∑ i ∈ Finset.range (m + 1), f i := by
  induction m generalizing v with
  | zero => exact ⟨fun _ ↦ v, fun i hi ↦ by rw [Nat.le_zero.mp hi]; exact hv, by simp⟩
  | succ m ih =>
    set K := inclSubspace (F := F) (V := V) k m
    set u := K.starProjection v
    have hu_mem : u ∈ K := K.starProjection_apply_mem v
    have hw_mem : v - u ∈ harmonicSubspace k (m + 1) :=
      ⟨Submodule.sub_mem _ hv (inclSubspace_mono (Nat.le_succ m) hmk hu_mem),
        Submodule.sub_starProjection_mem_orthogonal v⟩
    obtain ⟨g, hg_mem, hg_sum⟩ := ih (Nat.le_of_succ_le hmk) hu_mem
    let f : ℕ → Space F V k := fun i ↦ if i = m + 1 then v - u else g i
    refine ⟨f, fun i hi ↦ ?_, ?_⟩
    · rcases eq_or_lt_of_le hi with rfl | hlt
      · simpa only [f, ↓reduceIte] using hw_mem
      · simpa only [f, hlt.ne, ↓reduceIte] using hg_mem i (Nat.lt_succ_iff.mp hlt)
    · rw [Finset.sum_range_succ]
      have hfm1 : f (m + 1) = v - u := by simp [f]
      have hcongr : ∑ x ∈ Finset.range (m + 1), f x = ∑ x ∈ Finset.range (m + 1), g x :=
        Finset.sum_congr rfl fun x hx ↦ by simp [f, (Finset.mem_range.mp hx).ne]
      rw [hfm1, hcongr, ← hg_sum, add_sub_cancel]

/-- **Orthogonal Harmonic Decomposition**: every $v \in \mathrm{Space}\,F\,V\,k$ decomposes as
$v = \sum_{i = 0}^k f_i$ with $f_i \in V_{k, i}$ and Parseval identity
$\|v\|^2 = \sum_{i = 0}^k \|f_i\|^2$. -/
theorem exists_harmonic_decomp {k : ℕ} (v : Space F V k) :
    ∃ f : ℕ → Space F V k,
      (∀ i ≤ k, f i ∈ harmonicSubspace k i) ∧
      v = ∑ i ∈ Finset.range (k + 1), f i ∧
      ‖v‖ ^ 2 = ∑ i ∈ Finset.range (k + 1), ‖f i‖ ^ 2 := by
  obtain ⟨f, hf_mem, hf_sum⟩ :=
    exists_harmonic_sum_of_mem_inclSubspace le_rfl (by simp : v ∈ inclSubspace k k)
  refine ⟨f, hf_mem, hf_sum, ?_⟩
  rw [← real_inner_self_eq_norm_sq]; conv_lhs => rw [hf_sum]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [inner_sum, Finset.sum_eq_single i]
  · exact real_inner_self_eq_norm_sq (f i)
  · intro j hj hji
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact harmonicSubspace_orthogonal hik hjk hji.symm (hf_mem i hik) (hf_mem j hjk)
  · intro h; exact absurd hi h

private lemma card_sup_le_slice_fintype {F' : Type*} [DivisionRing F'] [Fintype F']
    {V' : Type*} [AddCommGroup V'] [Module F' V'] [Fintype V'] {k : ℕ}
    (R T : Submodule F' V')
    [DecidablePred fun A : Grassmannian F' k V' ↦ R ≤ A.submodule ∧ T ≤ A.submodule] :
    ((Finset.univ.filter
      (fun A : Grassmannian F' k V' ↦ R ≤ A.submodule ∧ T ≤ A.submodule)).card : ℝ) =
      if Module.finrank F' ↥(R ⊔ T) ≤ k then
        (qBinom (Fintype.card F') (Module.finrank F' V' - Module.finrank F' ↥(R ⊔ T))
          (k - Module.finrank F' ↥(R ⊔ T)) : ℝ)
      else 0 := by
  classical
  rw [Finset.filter_congr_decidable]
  by_cases hle : Module.finrank F' ↥(R ⊔ T) ≤ k
  · simp only [hle, ↓reduceIte, ← natCast_qBinom]
    have hcard := Submodule.card_le_and_le_and_finrank_eq
      (hua := (le_top : R ⊔ T ≤ (⊤ : Submodule F' V'))) (k - Module.finrank F' ↥(R ⊔ T))
    rw [finrank_top, Nat.add_sub_of_le hle] at hcard
    norm_cast; rw [← hcard]
    exact Finset.card_bij (fun A _ ↦ A.submodule)
      (fun A hA ↦ by
        have h := (Finset.mem_filter.mp hA).2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, sup_le h.1 h.2, le_top, A.finrank_submodule⟩)
      (fun _ _ _ _ h ↦ Grassmannian.ext h)
      (fun b hb ↦ by
        have h := (Finset.mem_filter.mp hb).2
        exact ⟨mkGrassmannian b h.2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          le_sup_left.trans h.1, le_sup_right.trans h.1⟩, rfl⟩)
  · simp only [hle, ↓reduceIte, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro A _ hA
    have hdim := Submodule.finrank_mono (sup_le hA.1 hA.2)
    rw [A.finrank_submodule] at hdim
    exact hle hdim

private lemma inclOp_pred_inclOpAdj_eq_zero {k i : ℕ} (hi : 1 ≤ i) {y : Space F V i}
    (hy : y ∈ LinearMap.ker (inclOp (i - 1) i)) :
    inclOp (i - 1) k (inclOpAdj i k y) = 0 := by
  cases nonempty_fintype F
  classical
  ext R
  rw [inclOp_apply_filter]
  have hstep1 :
      ∑ A ∈ Finset.univ.filter (fun A : Grassmannian F k V ↦ R.submodule ≤ A.submodule),
          inclOpAdj i k y A =
        ∑ T : Grassmannian F i V,
          ((Finset.univ.filter
            (fun A : Grassmannian F k V ↦
              R.submodule ≤ A.submodule ∧ T.submodule ≤ A.submodule)).card :
            ℝ) * y T := by
    simp_rw [inclOpAdj_apply_filter, Finset.sum_filter]
    have h1 : ∀ A : Grassmannian F k V,
        (if R.submodule ≤ A.submodule then
          ∑ T : Grassmannian F i V, if T.submodule ≤ A.submodule then y T else 0 else 0) =
        ∑ T : Grassmannian F i V,
          if R.submodule ≤ A.submodule ∧ T.submodule ≤ A.submodule then y T else 0 := by
      intro A
      by_cases hRA : R.submodule ≤ A.submodule <;> simp [hRA]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  let g : ℕ → ℝ := fun u ↦
    if 2 * i - 1 - u ≤ k then
      (qBinom (Fintype.card F) (Module.finrank F V - (2 * i - 1 - u)) (k - (2 * i - 1 - u)) : ℝ)
    else 0
  obtain ⟨c, hc⟩ := exists_qBinom_interp (Fintype.card F : ℝ) g i
  have hcard_g (T : Grassmannian F i V) :
      ((Finset.univ.filter
        (fun A : Grassmannian F k V ↦
          R.submodule ≤ A.submodule ∧ T.submodule ≤ A.submodule)).card : ℝ) =
        ∑ m ∈ Finset.range i,
          c m * ((Finset.univ.filter
            (fun Q : Grassmannian F m V ↦
              Q.submodule ≤ R.submodule ∧ Q.submodule ≤ T.submodule)).card :
            ℝ) := by
    rw [card_sup_le_slice_fintype R.submodule T.submodule]
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq R.submodule T.submodule
    rw [R.finrank_submodule, T.finrank_submodule] at hmod
    have hinf_le : Module.finrank F ↥(R.submodule ⊓ T.submodule) ≤ i - 1 := by
      simpa [R.finrank_submodule] using
        Submodule.finrank_mono (inf_le_left : R.submodule ⊓ T.submodule ≤ R.submodule)
    have hsup_eq : Module.finrank F ↥(R.submodule ⊔ T.submodule) =
        2 * i - 1 - Module.finrank F ↥(R.submodule ⊓ T.submodule) := by omega
    rw [hsup_eq]
    change g (Module.finrank F ↥(R.submodule ⊓ T.submodule)) = _
    rw [hc _ (by omega : Module.finrank F ↥(R.submodule ⊓ T.submodule) < i)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1
    rw [← natCast_qBinom]
    norm_cast
    rw [← Submodule.card_le_and_finrank_eq (R.submodule ⊓ T.submodule) m]
    exact Finset.card_bij (fun p hp ↦ mkGrassmannian p (Finset.mem_filter.mp hp).2.2)
      (fun p hp ↦ by
        have h := (Finset.mem_filter.mp hp).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (le_inf_iff.mp h.1).1,
          (le_inf_iff.mp h.1).2⟩)
      (fun _ _ _ _ h ↦ congrArg Grassmannian.submodule h)
      (fun Q hQ ↦ by
        have h := (Finset.mem_filter.mp hQ).2
        exact ⟨Q.submodule, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_inf h.1 h.2,
          Q.finrank_submodule⟩, Grassmannian.ext rfl⟩)
  rw [hstep1]
  simp_rw [hcard_g, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hzero_m : ∀ m ∈ Finset.range i,
      ∑ T : Grassmannian F i V,
        c m * ((Finset.univ.filter
          (fun Q : Grassmannian F m V ↦
            Q.submodule ≤ R.submodule ∧ Q.submodule ≤ T.submodule)).card : ℝ) *
          y T = 0 := by
    intro m hm
    have hmi : m ≤ i - 1 := by have := Finset.mem_range.mp hm; omega
    have hym : inclOp m i y = 0 := ker_inclOp_mono hmi (Nat.sub_le i 1) hy
    have hswap_Q :
        (∑ T : Grassmannian F i V,
          c m * ((Finset.univ.filter
            (fun Q : Grassmannian F m V ↦
              Q.submodule ≤ R.submodule ∧ Q.submodule ≤ T.submodule)).card :
              ℝ) * y T) =
        c m * ∑ Q ∈ Finset.univ.filter (fun Q : Grassmannian F m V ↦ Q.submodule ≤ R.submodule),
          inclOp m i y Q := by
      simp_rw [inclOp_apply_filter, Finset.mul_sum, Finset.sum_filter]
      have h1 : ∀ T : Grassmannian F i V,
          c m * ((Finset.univ.filter
            (fun Q : Grassmannian F m V ↦
              Q.submodule ≤ R.submodule ∧ Q.submodule ≤ T.submodule)).card :
              ℝ) * y T =
          ∑ Q : Grassmannian F m V,
            if Q.submodule ≤ R.submodule ∧ Q.submodule ≤ T.submodule then c m * y T else 0 := by
        intro T
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Q _ ↦ ?_
      by_cases hQR : Q.submodule ≤ R.submodule <;> simp [hQR]
    rw [hswap_Q, hym]; simp
  simpa using Finset.sum_eq_zero hzero_m

/-- **Exact Harmonic Image Characterization**: for every $i \ge 1$,
$V_{k, i} = W_{i, k}^{\top}(\ker W_{i - 1, i})$. -/
theorem harmonicSubspace_eq_map_ker {k i : ℕ} (hi : 1 ≤ i) :
    harmonicSubspace (F := F) (V := V) k i =
      (LinearMap.ker (inclOp (i - 1) i)).map (inclOpAdj i k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  refine le_antisymm ?_ ?_
  · rintro v ⟨⟨y, rfl⟩, hv_orth⟩
    set K := inclSubspace (F := F) (V := V) (m + 1) m
    set y₁ := K.starProjection y
    set y₂ := y - y₁
    have hy₁_mem : y₁ ∈ K := K.starProjection_apply_mem y
    have hy₂_ker : y₂ ∈ LinearMap.ker (inclOp m (m + 1)) := by
      rw [← orthogonal_inclSubspace_eq_ker]
      exact Submodule.sub_starProjection_mem_orthogonal y
    obtain ⟨w, hw⟩ := hy₁_mem
    have hy₁_img_mem : inclOpAdj (m + 1) k y₁ ∈ inclSubspace k m := by
      cases nonempty_fintype F
      rw [← hw, ← LinearMap.comp_apply, inclOpAdj_comp_inclOpAdj (Nat.le_succ m) k,
        LinearMap.smul_apply]
      exact Submodule.smul_mem _ _ ⟨w, rfl⟩
    have hy₂_img_orth : inclOpAdj (m + 1) k y₂ ∈ (inclSubspace k m)ᗮ := by
      rw [orthogonal_inclSubspace_eq_ker]
      exact inclOp_pred_inclOpAdj_eq_zero (Nat.succ_pos m) hy₂_ker
    have hy₁_img_orth : inclOpAdj (m + 1) k y₁ ∈ (inclSubspace k m)ᗮ := by
      have hdecomp : inclOpAdj (m + 1) k y₁ =
          inclOpAdj (m + 1) k y - inclOpAdj (m + 1) k y₂ := by
        rw [← map_sub]; congr 1; dsimp [y₂]; abel
      rw [hdecomp]
      exact Submodule.sub_mem _ hv_orth hy₂_img_orth
    have hy₁_zero : inclOpAdj (m + 1) k y₁ = 0 :=
      inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hy₁_img_orth _ hy₁_img_mem)
    refine ⟨y₂, hy₂_ker, ?_⟩
    rw [map_sub, hy₁_zero, sub_zero]
  · rintro v ⟨y, hy_ker, rfl⟩
    rw [harmonicSubspace_succ, orthogonal_inclSubspace_eq_ker]
    exact ⟨⟨y, rfl⟩, inclOp_pred_inclOpAdj_eq_zero (Nat.succ_pos m) hy_ker⟩

end HarmonicDecomposition

/-! ### 4. Spectral action and eigenvalue hierarchy of the $q$-Kneser operator -/

section SpectralAction

variable {F V : Type*} [DivisionRing F] [Fintype F] [AddCommGroup V] [Module F V] [Fintype V]

/-- Squared norm of the $V_{k, 0}$ component in a harmonic decomposition when
$k \le \dim_F V$: $\|f_0\|^2 = \bigl(\sum_A v(A)\bigr)^2 / \binom{\dim_F V}{k}_q$. -/
theorem norm_sq_harmonic_zero {k : ℕ} (hkn : k ≤ Module.finrank F V) {v : Space F V k}
    {f : ℕ → Space F V k} (hf_mem : ∀ i ≤ k, f i ∈ harmonicSubspace k i)
    (hf_sum : v = ∑ i ∈ Finset.range (k + 1), f i) :
    ‖f 0‖ ^ 2 =
      (∑ A : Grassmannian F k V, v A) ^ 2 /
        (qBinom (Fintype.card F) (Module.finrank F V) k : ℝ) := by
  obtain ⟨c, hc⟩ := mem_inclSubspace_zero_iff.mp (hf_mem 0 (Nat.zero_le k))
  let e₀ : Space F V k := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have he₀_mem : e₀ ∈ harmonicSubspace k 0 := mem_inclSubspace_zero_iff.mpr ⟨1, fun _ ↦ rfl⟩
  have hinner_v : @inner ℝ (Space F V k) _ e₀ v = ∑ A : Grassmannian F k V, v A := by
    rw [inner_space_eq_sum]
    exact Finset.sum_congr rfl fun A _ ↦ one_mul (v A)
  have hinner_sum : @inner ℝ (Space F V k) _ e₀ v = @inner ℝ (Space F V k) _ e₀ (f 0) := by
    rw [hf_sum, inner_sum, Finset.sum_eq_single 0]
    · intro i hi hi0
      exact harmonicSubspace_orthogonal (Nat.zero_le k)
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hi0.symm he₀_mem
        (hf_mem i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0
  have hinner_f0 : @inner ℝ (Space F V k) _ e₀ (f 0) =
      c * (qBinom (Fintype.card F) (Module.finrank F V) k : ℝ) := by
    rw [inner_space_eq_sum]
    have h1 : ∑ A : Grassmannian F k V, e₀ A * f 0 A = ∑ _A : Grassmannian F k V, c :=
      Finset.sum_congr rfl fun A _ ↦ (one_mul (f 0 A)).trans (hc A)
    rw [h1, Finset.sum_const, Finset.card_univ, card_grassmannian, nsmul_eq_mul, natCast_qBinom,
      mul_comm]
  have hnorm_f0 : ‖f 0‖ ^ 2 = c ^ 2 * (qBinom (Fintype.card F) (Module.finrank F V) k : ℝ) := by
    rw [norm_sq_space_eq_sum]
    have h1 : ∑ A : Grassmannian F k V, (f 0 A) ^ 2 = ∑ _A : Grassmannian F k V, c ^ 2 :=
      Finset.sum_congr rfl fun A _ ↦ by rw [hc A]
    rw [h1, Finset.sum_const, Finset.card_univ, card_grassmannian, nsmul_eq_mul, natCast_qBinom,
      mul_comm]
  have hpos : (0 : ℝ) < (qBinom (Fintype.card F) (Module.finrank F V) k : ℝ) :=
    pos_qBinom_real (Fintype.card F) hkn
  have hsum_eq : ∑ A : Grassmannian F k V, v A =
      c * (qBinom (Fintype.card F) (Module.finrank F V) k : ℝ) :=
    hinner_v.symm.trans (hinner_sum.trans hinner_f0)
  rw [hsum_eq, hnorm_f0]
  field_simp [hpos.ne']

/-- Quotient-space enumeration of $k$-dimensional subspaces containing an $i$-subspace $T$ and
intersecting an $s$-subspace $S$ trivially ($S \sqcap T = \bot$, $i \le k$): there are
$\binom{\dim_F V - s - i}{k - i}_q q^{s (k - i)}$ such subspaces. -/
theorem card_le_and_finrank_eq_and_disjoint {s i k : ℕ} (hik : i ≤ k)
    (S : Grassmannian F s V) (T : Grassmannian F i V) (hST : Disjoint S.submodule T.submodule)
    [DecidablePred fun B : Grassmannian F k V ↦
      T.submodule ≤ B.submodule ∧ Disjoint S.submodule B.submodule] :
    (Finset.univ.filter
      (fun B : Grassmannian F k V ↦
        T.submodule ≤ B.submodule ∧ Disjoint S.submodule B.submodule)).card =
      qBinom (Fintype.card F) (Module.finrank F V - s - i) (k - i) *
        Fintype.card F ^ (s * (k - i)) := by
  classical
  rw [Finset.filter_congr_decidable]
  let π := T.submodule.mkQ
  have hsurj : Function.Surjective π := T.submodule.mkQ_surjective
  have hker : LinearMap.ker π = T.submodule := T.submodule.ker_mkQ
  have hdim_quot : Module.finrank F (V ⧸ T.submodule) = Module.finrank F V - i := by
    have hrn := LinearMap.finrank_range_add_finrank_ker π
    rw [T.submodule.range_mkQ, finrank_top, hker, T.finrank_submodule] at hrn
    omega
  have hdim_mapS : Module.finrank F ↥(S.submodule.map π) = s := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (π.comp S.submodule.subtype)
    have hrange : LinearMap.range (π.comp S.submodule.subtype) = S.submodule.map π := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    have hkerS : LinearMap.ker (π.comp S.submodule.subtype) = ⊥ := by
      ext x
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, Submodule.mem_bot]
      refine ⟨fun hx ↦ ?_, fun hx ↦ by simp [hx]⟩
      have hxT : (x : V) ∈ T.submodule := hker ▸ LinearMap.mem_ker.mpr hx
      have hxST : (x : V) ∈ S.submodule ⊓ T.submodule := ⟨x.property, hxT⟩
      rw [disjoint_iff.mp hST] at hxST
      exact Subtype.ext ((Submodule.mem_bot F).mp hxST)
    rw [hrange, hkerS, finrank_bot, add_zero, S.finrank_submodule] at hrn
    exact hrn
  have hdim_mapB {B : Submodule F V} (hTB : T.submodule ≤ B) :
      Module.finrank F ↥(B.map π) + i = Module.finrank F B := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (π.comp B.subtype)
    have hrange : LinearMap.range (π.comp B.subtype) = B.map π := by
      rw [LinearMap.range_comp, Submodule.range_subtype]
    have hkerB : LinearMap.ker (π.comp B.subtype) = T.submodule.comap B.subtype := by
      ext x; simp [LinearMap.mem_ker, ← hker]
    rw [hrange, hkerB, (Submodule.comapSubtypeEquivOfLe hTB).finrank_eq, T.finrank_submodule] at hrn
    exact hrn
  have hdisj_iff {B : Submodule F V} (hTB : T.submodule ≤ B) :
      Disjoint S.submodule B ↔ B.map π ⊓ S.submodule.map π = ⊥ := by
    rw [disjoint_iff, eq_bot_iff, eq_bot_iff]
    refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
    · rcases hx with ⟨⟨b, hbB, rfl⟩, ⟨y, hyS, hyb⟩⟩
      have hdiff : y - b ∈ T.submodule := by
        rw [← hker, LinearMap.mem_ker, map_sub, hyb, sub_self]
      have hyB : y ∈ B := by simpa using add_mem hbB (hTB hdiff)
      have hy0 : y = 0 := (Submodule.mem_bot F).mp (h ⟨hyS, hyB⟩)
      rw [← hyb, hy0, map_zero]
      exact Submodule.zero_mem ⊥
    · rcases hx with ⟨hxS, hxB⟩
      have hπ0 : π x = 0 :=
        (Submodule.mem_bot F).mp (h ⟨Submodule.mem_map_of_mem hxB, Submodule.mem_map_of_mem hxS⟩)
      have hxT : x ∈ T.submodule := hker ▸ LinearMap.mem_ker.mpr hπ0
      have hxST : x ∈ S.submodule ⊓ T.submodule := ⟨hxS, hxT⟩
      rwa [disjoint_iff.mp hST] at hxST
  have hbij :
      (Finset.univ.filter
        (fun B : Grassmannian F k V ↦
          T.submodule ≤ B.submodule ∧ Disjoint S.submodule B.submodule)).card =
      (Finset.univ.filter
        (fun U : Submodule F (V ⧸ T.submodule) ↦
          Module.finrank F U = Module.finrank F (⊥ : Submodule F (V ⧸ T.submodule)) + (k - i) ∧
            U ⊓ S.submodule.map π = ⊥)).card := by
    have hTU_all (U : Submodule F (V ⧸ T.submodule)) : T.submodule ≤ U.comap π := fun x hx ↦ by
      rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hx]
      exact U.zero_mem
    refine Finset.card_bij' (fun B _ ↦ B.submodule.map π)
      (fun U hU ↦ mkGrassmannian (U.comap π) ?_) ?_ ?_ ?_ ?_
    · have h := (Finset.mem_filter.mp hU).2
      have hd := hdim_mapB (hTU_all U)
      rw [Submodule.map_comap_eq_of_surjective hsurj U, h.1, finrank_bot, zero_add] at hd; omega
    · intro B hB
      have h := (Finset.mem_filter.mp hB).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (hdisj_iff h.1).mp h.2⟩
      have hd := hdim_mapB h.1
      rw [B.finrank_submodule] at hd; rw [finrank_bot, zero_add]; omega
    · intro U hU
      have h := (Finset.mem_filter.mp hU).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hTU_all U, (hdisj_iff (hTU_all U)).mpr ?_⟩
      rw [Submodule.map_comap_eq_of_surjective hsurj U]; exact h.2
    · intro B hB
      apply Grassmannian.ext
      change (B.submodule.map π).comap π = B.submodule
      rw [Submodule.comap_map_eq, hker, sup_eq_left.mpr (Finset.mem_filter.mp hB).2.1]
    · intro U _; exact Submodule.map_comap_eq_of_surjective hsurj U
  rw [hbij, Submodule.card_finrank_eq_add_and_inf_eq (S.submodule.map π) ⊥ bot_le (k - i),
    hdim_quot, hdim_mapS, finrank_bot, Nat.sub_zero, Nat.sub_right_comm]

/-- Intertwining identity between `disjOp` and `inclOpAdj` for $i \le k$:
$\overline{W}_{s, k} \circ W_{i, k}^{\top} = \binom{\dim_F V - s - i}{k - i}_q q^{s (k - i)}
\overline{W}_{s, i}$. -/
theorem disjOp_comp_inclOpAdj (s : ℕ) {i k : ℕ} (hik : i ≤ k) :
    (disjOp (F := F) (V := V) s k).comp (inclOpAdj i k) =
      ((qBinom (Fintype.card F) (Module.finrank F V - s - i) (k - i) : ℝ) *
        (Fintype.card F : ℝ) ^ (s * (k - i))) • disjOp s i := by
  classical
  ext y S
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
    disjOp_apply_filter, inclOpAdj_apply_filter]
  have hswap :
      ∑ B ∈ Finset.univ.filter (fun B : Grassmannian F k V ↦ Disjoint S.submodule B.submodule),
        ∑ T ∈ Finset.univ.filter (fun T : Grassmannian F i V ↦ T.submodule ≤ B.submodule), y T =
      ∑ T ∈ Finset.univ.filter (fun T : Grassmannian F i V ↦ Disjoint S.submodule T.submodule),
        ∑ _B ∈ Finset.univ.filter
          (fun B : Grassmannian F k V ↦ T.submodule ≤ B.submodule ∧
            Disjoint S.submodule B.submodule),
          y T := by
    simp_rw [Finset.sum_filter]
    have h1 : ∀ B : Grassmannian F k V,
        (if Disjoint S.submodule B.submodule then
          ∑ T : Grassmannian F i V, if T.submodule ≤ B.submodule then y T else 0 else 0) =
        ∑ T : Grassmannian F i V,
          if T.submodule ≤ B.submodule ∧ Disjoint S.submodule B.submodule then y T else 0 := by
      intro B
      by_cases hSB : Disjoint S.submodule B.submodule <;> simp [hSB]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    by_cases hST : Disjoint S.submodule T.submodule
    · simp [hST]
    · simp only [hST, ↓reduceIte]
      exact Finset.sum_eq_zero fun B _ ↦ by
        have : ¬ (T.submodule ≤ B.submodule ∧ Disjoint S.submodule B.submodule) :=
          fun h ↦ hST (h.2.mono_right h.1)
        simp [this]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [Finset.sum_const, nsmul_eq_mul,
    card_le_and_finrank_eq_and_disjoint hik S T (Finset.mem_filter.mp hT).2]
  push_cast; ring

/-- Action of `disjOp s i` on $\ker(W_{i - 1, i})$ ($i \ge 1$) via subspace $q$-Möbius inversion:
$\overline{W}_{s, i} y = (-1)^i q^{\binom{i}{2}} W_{i, s}^{\top} y$. -/
theorem disjOp_eq_smul_inclOpAdj_of_mem_ker (s : ℕ) {i : ℕ} (hi : 1 ≤ i) {y : Space F V i}
    (hy : y ∈ LinearMap.ker (inclOp (i - 1) i)) :
    disjOp s i y =
      ((-1 : ℝ) ^ i * (Fintype.card F : ℝ) ^ i.choose 2) • inclOpAdj i s y := by
  classical
  ext S
  simp only [PiLp.smul_apply, smul_eq_mul, disjOp_apply_filter, inclOpAdj_apply_filter]
  have h1 :
      ∑ T ∈ Finset.univ.filter (fun T : Grassmannian F i V ↦ Disjoint S.submodule T.submodule),
          y T =
        ∑ T : Grassmannian F i V,
          (if S.submodule ⊓ T.submodule = ⊥ then (1 : ℝ) else 0) * y T := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [disjoint_iff]
    split_ifs <;> ring
  have h2 (T : Grassmannian F i V) :
      (if S.submodule ⊓ T.submodule = ⊥ then (1 : ℝ) else 0) =
        ∑ R ∈ Finset.univ.filter (fun R : Submodule F V ↦ R ≤ S.submodule),
          (if R ≤ T.submodule then
            (-1 : ℝ) ^ (Module.finrank F R) * (Fintype.card F : ℝ) ^ (Module.finrank F R).choose 2
          else 0) := by
    rw [← sum_subspace_qMobius_eq_ite (S.submodule ⊓ T.submodule), ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext R; simp [le_inf_iff]
  rw [h1]
  simp_rw [h2, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hsplit :
      (Finset.univ.filter (fun R : Submodule F V ↦ R ≤ S.submodule)) =
        (Finset.univ.filter
          (fun R : Submodule F V ↦ R ≤ S.submodule ∧ Module.finrank F R = i)) ∪
        (Finset.univ.filter
          (fun R : Submodule F V ↦ R ≤ S.submodule ∧ Module.finrank F R ≠ i)) := by
    ext R
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    tauto
  have hdisj : Disjoint
      (Finset.univ.filter (fun R : Submodule F V ↦ R ≤ S.submodule ∧ Module.finrank F R = i))
      (Finset.univ.filter (fun R : Submodule F V ↦ R ≤ S.submodule ∧ Module.finrank F R ≠ i)) :=
    Finset.disjoint_left.mpr fun R h1 h2 ↦ (Finset.mem_filter.mp h2).2.2
      (Finset.mem_filter.mp h1).2.2
  rw [hsplit, Finset.sum_union hdisj]
  have hvanish :
      ∑ R ∈ Finset.univ.filter
          (fun R : Submodule F V ↦ R ≤ S.submodule ∧ Module.finrank F R ≠ i),
        ∑ T : Grassmannian F i V,
          (if R ≤ T.submodule then
            (-1 : ℝ) ^ (Module.finrank F R) * (Fintype.card F : ℝ) ^ (Module.finrank F R).choose 2
          else 0) * y T = 0 := by
    refine Finset.sum_eq_zero fun R hR ↦ ?_
    have hne : Module.finrank F R ≠ i := (Finset.mem_filter.mp hR).2.2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · set m := Module.finrank F R with hm_def
      have hym : inclOp m i y = 0 := ker_inclOp_mono (by omega : m ≤ i - 1) (Nat.sub_le i 1) hy
      let R₀ : Grassmannian F m V := mkGrassmannian R hm_def.symm
      have heval : inclOp m i y R₀ = 0 := by rw [hym]; rfl
      rw [inclOp_apply_filter] at heval
      calc ∑ T : Grassmannian F i V,
            (if R ≤ T.submodule then
              (-1 : ℝ) ^ m * (Fintype.card F : ℝ) ^ m.choose 2 else 0) * y T
          = ((-1 : ℝ) ^ m * (Fintype.card F : ℝ) ^ m.choose 2) *
              ∑ T ∈ Finset.univ.filter
                (fun T : Grassmannian F i V ↦ R₀.submodule ≤ T.submodule), y T := by
            rw [Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun T _ ↦ ?_
            change _ = if R ≤ T.submodule then _ else _; split_ifs <;> ring
        _ = 0 := by rw [heval, mul_zero]
    · refine Finset.sum_eq_zero fun T _ ↦ ?_
      have hnot : ¬ R ≤ T.submodule := fun hle ↦ by
        have := Submodule.finrank_mono hle; rw [T.finrank_submodule] at this; omega
      simp [hnot]
  rw [hvanish, add_zero, Finset.mul_sum]
  refine Finset.sum_bij (fun R hR ↦ mkGrassmannian R (Finset.mem_filter.mp hR).2.2)
    (fun R hR ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hR).2.1⟩)
    (fun _ _ _ _ h ↦ congrArg Grassmannian.submodule h) ?_ ?_
  · intro T hT
    exact ⟨T.submodule, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hT).2, T.finrank_submodule⟩, Grassmannian.ext rfl⟩
  · intro R hR
    have hRi : Module.finrank F R = i := (Finset.mem_filter.mp hR).2.2
    let T₀ : Grassmannian F i V := mkGrassmannian R hRi
    rw [Finset.sum_eq_single T₀]
    · simp [T₀, hRi]
    · intro T _ hne
      have hnot : ¬ R ≤ T.submodule := fun hle ↦
        hne (Grassmannian.ext (Submodule.eq_of_le_of_finrank_eq hle
          (hRi.trans T.finrank_submodule.symm)).symm)
      simp [hnot]
    · intro hmem; exact absurd (Finset.mem_univ T₀) hmem

/-- The $i$-th eigenvalue of the $q$-Kneser adjacency operator $\overline{W}_{k, k}$ on $V_{k, i}$:
$\lambda_i(q, n, k) = (-1)^i q^{k(k - i) + \binom{i}{2}} \binom{n - k - i}{k - i}_q$. -/
def kneserEigenvalue (q n k i : ℕ) : ℝ :=
  (-1 : ℝ) ^ i * (q : ℝ) ^ (k * (k - i) + i.choose 2) * (qBinom q (n - k - i) (k - i) : ℝ)

/-- Definitional unfolding of `GrassmannScheme.kneserEigenvalue`. -/
theorem kneserEigenvalue_def (q n k i : ℕ) :
    kneserEigenvalue q n k i =
      (-1 : ℝ) ^ i * (q : ℝ) ^ (k * (k - i) + i.choose 2) * (qBinom q (n - k - i) (k - i) : ℝ) :=
  rfl

@[simp, grind =]
theorem kneserEigenvalue_zero (q n k : ℕ) :
    kneserEigenvalue q n k 0 = (q : ℝ) ^ (k * k) * (qBinom q (n - k) k : ℝ) := by
  simp [kneserEigenvalue_def]

/-- Explicit formula for the first $q$-Kneser eigenvalue $\lambda_1(q, n, k)$. -/
theorem kneserEigenvalue_one (q n k : ℕ) :
    kneserEigenvalue q n k 1 =
      -((q : ℝ) ^ (k * (k - 1)) * (qBinom q (n - k - 1) (k - 1) : ℝ)) := by
  simp [kneserEigenvalue_def]

/-- **Spectral Action of the $q$-Kneser Operator**: for every $k \in \mathbb{N}$, every $i \le k$,
and every vector $v \in V_{k, i}$,
$\overline{W}_{k, k} v = \lambda_i(|F|, \dim_F V, k) \cdot v$. -/
theorem disjOp_self_eq_smul_of_mem_harmonicSubspace {k i : ℕ} (hik : i ≤ k) {v : Space F V k}
    (hv : v ∈ harmonicSubspace k i) :
    disjOp k k v = kneserEigenvalue (Fintype.card F) (Module.finrank F V) k i • v := by
  rcases eq_or_ne i 0 with rfl | hi0
  · obtain ⟨y, rfl⟩ := hv
    have hcomp := LinearMap.congr_fun (disjOp_comp_inclOpAdj (F := F) (V := V) k (Nat.zero_le k)) y
    have hdisj0 : disjOp (F := F) (V := V) k 0 y = inclOpAdj 0 k y := by
      classical
      ext S; rw [disjOp_apply_filter, inclOpAdj_apply_filter]; congr 1; ext T
      rw [@Subsingleton.elim _ Grassmannian.subsingleton_zero T (Grassmannian.defaultZero F V)]
      simp
    rw [LinearMap.comp_apply, LinearMap.smul_apply, hdisj0] at hcomp
    rw [hcomp, kneserEigenvalue_zero]; simp [mul_comm]
  · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
    rw [harmonicSubspace_eq_map_ker hi1] at hv
    obtain ⟨y, hy_ker, rfl⟩ := hv
    have hcomp := LinearMap.congr_fun (disjOp_comp_inclOpAdj (F := F) (V := V) k hik) y
    rw [LinearMap.comp_apply, LinearMap.smul_apply,
      disjOp_eq_smul_inclOpAdj_of_mem_ker k hi1 hy_ker, smul_smul] at hcomp
    rw [hcomp, kneserEigenvalue_def]; congr 1; rw [pow_add]; ring

/-- Strict negativity of the first $q$-Kneser eigenvalue $\lambda_1(q, n, k)$ for $q \ge 1$,
$k \ge 1$, and $2k \le n$. -/
theorem kneserEigenvalue_one_neg {q n k : ℕ} (hq : 1 ≤ q) (hk : 1 ≤ k) (h2k : 2 * k ≤ n) :
    kneserEigenvalue q n k 1 < 0 := by
  rw [kneserEigenvalue_one, Left.neg_neg_iff]
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  exact mul_pos (pow_pos hqpos _) (pos_qBinom_real q (by omega : k - 1 ≤ n - k - 1))

/-- **Strict Minimum Eigenvalue Theorem**: for every $q \ge 2$, $2k \le n$, and $2 \le i \le k$,
$\lambda_1(q, n, k) < \lambda_i(q, n, k)$ holds strictly (including at $n = 2k$). -/
theorem kneserEigenvalue_one_lt_of_two_le {q n k i : ℕ} (hq : 2 ≤ q) (h2k : 2 * k ≤ n)
    (hi2 : 2 ≤ i) (hik : i ≤ k) :
    kneserEigenvalue q n k 1 < kneserEigenvalue q n k i := by
  have hk1 : 1 ≤ k := by omega
  rcases Nat.even_or_odd i with heven | hodd
  · have hnonneg : 0 ≤ kneserEigenvalue q n k i := by
      rw [kneserEigenvalue_def, heven.neg_one_pow, one_mul, ← natCast_qBinom]
      positivity
    exact (kneserEigenvalue_one_neg (by omega) hk1 h2k).trans_le hnonneg
  · rw [kneserEigenvalue_one, kneserEigenvalue_def, hodd.neg_one_pow, neg_one_mul, neg_mul,
      neg_lt_neg_iff, ← natCast_qBinom, ← natCast_qBinom]
    have hexp : k * (k - i) + i.choose 2 < k * (k - 1) := by
      have h2m : 2 * i.choose 2 = i * (i - 1) := by
        rw [Nat.choose_two_right, mul_comm,
          Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self i))]
      have hi1 : 1 ≤ i := by omega
      zify [hik, hk1, hi1] at h2m ⊢; nlinarith
    have hpow_lt : q ^ (k * (k - i) + i.choose 2) < q ^ (k * (k - 1)) :=
      Nat.pow_lt_pow_right (by omega : 1 < q) hexp
    have hbin_pos : 0 < qBinom q (n - k - i) (k - i) :=
      Nat.qBinom_pos q (by omega : k - i ≤ n - k - i)
    have hbin_le : qBinom q (n - k - i) (k - i) ≤ qBinom q (n - k - 1) (k - 1) := by
      simpa [show n - k - i + (i - 1) = n - k - 1 by omega,
        show k - i + (i - 1) = k - 1 by omega] using
        qBinom_le_add_add q (n - k - i) (k - i) (i - 1)
    have hnat_lt :
        q ^ (k * (k - i) + i.choose 2) * qBinom q (n - k - i) (k - i) <
          q ^ (k * (k - 1)) * qBinom q (n - k - 1) (k - 1) :=
      (Nat.mul_lt_mul_of_pos_right hpow_lt hbin_pos).trans_le
        (Nat.mul_le_mul_left (q ^ (k * (k - 1))) hbin_le)
    exact_mod_cast hnat_lt

/-- **Hoffman Ratio Identity**: for $q \ge 2$, $k \ge 1$, and $2k \le n$,
$(\lambda_0(q, n, k) - \lambda_1(q, n, k)) \binom{n - 1}{k - 1}_q =
(-\lambda_1(q, n, k)) \binom{n}{k}_q$. -/
theorem kneserEigenvalue_zero_sub_one_mul {q n k : ℕ} (hq : 2 ≤ q) (hk : 1 ≤ k)
    (h2k : 2 * k ≤ n) :
    (kneserEigenvalue q n k 0 - kneserEigenvalue q n k 1) * (qBinom q (n - 1) (k - 1) : ℝ) =
      (-kneserEigenvalue q n k 1) * (qBinom q n k : ℝ) := by
  set L₀ : ℕ := q ^ (k * k) * qBinom q (n - k) k
  set L₁ : ℕ := q ^ (k * (k - 1)) * qBinom q (n - k - 1) (k - 1)
  have hqk_pos : 0 < q ^ k - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by omega))
  have hqk_ge : 1 ≤ q ^ k := Nat.one_le_pow k q (by omega)
  have hqn_ge : q ^ k ≤ q ^ n := Nat.pow_le_pow_right (by omega) (by omega)
  have habs1 : qBinom q n k * (q ^ k - 1) = qBinom q (n - 1) (k - 1) * (q ^ n - 1) := by
    simpa [show n - 1 + 1 = n by omega, show k - 1 + 1 = k by omega] using
      qBinom_succ_succ_mul_pow_sub_one q (by omega : k - 1 ≤ n - 1)
  have habs2 :
      qBinom q (n - k) k * (q ^ k - 1) = qBinom q (n - k - 1) (k - 1) * (q ^ (n - k) - 1) := by
    simpa [show n - k - 1 + 1 = n - k by omega, show k - 1 + 1 = k by omega] using
      qBinom_succ_succ_mul_pow_sub_one q (by omega : k - 1 ≤ n - k - 1)
  have hexp_k : k * k = k * (k - 1) + k := by
    cases k with | zero => omega | succ m => simp; ring
  have hL0 : L₀ * (q ^ k - 1) = L₁ * (q ^ n - q ^ k) := by
    dsimp only [L₀, L₁]
    calc q ^ (k * k) * qBinom q (n - k) k * (q ^ k - 1)
        = q ^ (k * (k - 1)) * q ^ k * (qBinom q (n - k) k * (q ^ k - 1)) := by
          rw [hexp_k, pow_add]; ring
      _ = q ^ (k * (k - 1)) * qBinom q (n - k - 1) (k - 1) *
            (q ^ k * (q ^ (n - k) - 1)) := by rw [habs2]; ring
      _ = q ^ (k * (k - 1)) * qBinom q (n - k - 1) (k - 1) * (q ^ n - q ^ k) := by
          congr 1; rw [Nat.mul_sub_left_distrib, mul_one, ← pow_add, show k + (n - k) = n by omega]
  have hLsum : (L₀ + L₁) * (q ^ k - 1) = L₁ * (q ^ n - 1) := by
    rw [add_mul, hL0, ← mul_add]; congr 1; omega
  have hnat_eq : (L₀ + L₁) * qBinom q (n - 1) (k - 1) = L₁ * qBinom q n k := by
    apply Nat.eq_of_mul_eq_mul_right hqk_pos
    calc (L₀ + L₁) * qBinom q (n - 1) (k - 1) * (q ^ k - 1)
        = (L₀ + L₁) * (q ^ k - 1) * qBinom q (n - 1) (k - 1) := by ring
      _ = L₁ * (qBinom q (n - 1) (k - 1) * (q ^ n - 1)) := by rw [hLsum]; ring
      _ = L₁ * qBinom q n k * (q ^ k - 1) := by rw [← habs1]; ring
  rw [kneserEigenvalue_zero, kneserEigenvalue_one, sub_neg_eq_add, neg_neg,
    ← natCast_qBinom, ← natCast_qBinom, ← natCast_qBinom, ← natCast_qBinom]
  dsimp only [L₀, L₁] at hnat_eq
  exact_mod_cast hnat_eq

end SpectralAction

/-! ### 5. Non-vacuity and concrete evaluation witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` evaluation of the three $q$-Kneser eigenvalues on $2$-planes in
$\mathbb{F}_2^4$: $\lambda_0 = 16$, $\lambda_1 = -4$, and $\lambda_2 = 2$. -/
theorem kneserEigenvalue_two_four_two_eval :
    Nontrivial (Fin 4 → ZMod 2) ∧
      kneserEigenvalue 2 4 2 0 = 16 ∧
      kneserEigenvalue 2 4 2 1 = -4 ∧
      kneserEigenvalue 2 4 2 2 = 2 := by
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · rw [kneserEigenvalue_zero, qBinom_self]; norm_num
  · rw [kneserEigenvalue_one, qBinom_self]; norm_num
  · simp [kneserEigenvalue_def]

/-- Concrete `[Nontrivial]` positive and negative witnesses for `GrassmannScheme.inclSubspace` and
`GrassmannScheme.harmonicSubspace` on lines in $\mathbb{F}_2^3$. -/
theorem exists_harmonicSubspace_witness_zmod_two_fin_three :
    Nontrivial (Fin 3 → ZMod 2) ∧
      (∃ v : Space (ZMod 2) (Fin 3 → ZMod 2) 1,
        v ≠ 0 ∧ v ∈ harmonicSubspace (F := ZMod 2) (V := Fin 3 → ZMod 2) 1 0) ∧
      (∃ w : Space (ZMod 2) (Fin 3 → ZMod 2) 1,
        ¬ w ∈ inclSubspace (F := ZMod 2) (V := Fin 3 → ZMod 2) 1 0) := by
  classical
  let e₀ : Space (ZMod 2) (Fin 3 → ZMod 2) 1 := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hcard : Fintype.card (Grassmannian (ZMod 2) 1 (Fin 3 → ZMod 2)) = 7 := by
    rw [card_grassmannian, ZMod.card 2, Module.finrank_fin_fun]; exact qBinom_two_three_one
  obtain ⟨L₀⟩ := Fintype.card_pos_iff.mp (hcard.symm ▸ by norm_num :
    0 < Fintype.card (Grassmannian (ZMod 2) 1 (Fin 3 → ZMod 2)))
  obtain ⟨L₁, hne⟩ := Fintype.exists_ne_of_one_lt_card
    (hcard.symm ▸ by norm_num : 1 < Fintype.card (Grassmannian (ZMod 2) 1 (Fin 3 → ZMod 2))) L₀
  refine ⟨inferInstance, ⟨e₀, fun h0 ↦ ?_, mem_inclSubspace_zero_iff.mpr ⟨1, fun _ ↦ rfl⟩⟩, ?_⟩
  · have : (1 : ℝ) = 0 := congrArg (fun f : Space _ _ 1 ↦ f L₀) h0; norm_num at this
  · refine ⟨WithLp.toLp 2 (fun L ↦ if L = L₀ then (1 : ℝ) else 0), fun hmem ↦ ?_⟩
    obtain ⟨c, hc⟩ := mem_inclSubspace_zero_iff.mp hmem
    have h0 : (1 : ℝ) = c := by simpa using hc L₀
    have h1 : (0 : ℝ) = c := by simpa [hne] using hc L₁
    linarith

end Witnesses

end GrassmannScheme
end
