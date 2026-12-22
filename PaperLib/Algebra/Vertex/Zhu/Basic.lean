module

public import PaperLib.Algebra.Vertex.GradingRestricted
public import PaperLib.Algebra.Vertex.Module.Basic
import PaperLib.Algebra.Vertex.Borcherds.Basic
import PaperLib.Algebra.Vertex.Borcherds.LieQuotient

/-!
# Zhu's Associative Algebra and Singular Subspaces of Vertex Modules
This module develops Zhu's associative algebra $A(V) = V / O(V)$ and its canonical action on the
singular subspace $\Omega(M)$ of any vertex module $M$, for any grading-restricted formal vertex
algebra `A : FormalVertexAxioms K V` over a characteristic-zero field `K`:
1. **Zhu's operations `zhuCirc`, `zhuStar`, and subspace `zhuIdeal` ($O(V)$)**: Extending from
   $a \in V_{(k)}$ by internal direct sum, $a \circ b = \sum_{j \ge 0} \binom{k}{j} a_{(j - 2)} b$,
   $a * b = \sum_{j \ge 0} \binom{k}{j} a_{(j - 1)} b$, and
   $O(V) = \mathrm{span}_K \{a \circ b \mid a, b \in V\}$. Establishes $T a + L_0 a \in O(V)$,
   $\sum_{j \ge 0} \binom{k + n}{j} a_{(j - 2 - m)} b \in O(V)$ ($n \le m$), skew-symmetry, the
   commutator formula, reduction of $a_{(-1)} b$, two-sided ideal closure of $O(V)$, associativity
   of $*$ modulo $O(V)$, vacuum unit laws, and centrality of any conformal vector $\omega$.
2. **The Zhu algebra `ZhuAlgebra`**: Dedicated carrier for $V / O(V)$ with `AddCommGroup`,
   `Module K`, `Ring`, and `Algebra K` instances, surjective projection `zhuMk`, and quotient laws.
3. **Singular subspace $\Omega(M)$ and `ZhuAlgebra`-module structure**: Defines
   `singularSubmodule W weight` and `moduleZeroMode W hgr`, proves stability, vanishing of $O(V)$,
   and multiplicativity $o(a * b) = o(a) \circ o(b)$ on $\Omega(M)$, and equips $\Omega(M)$ with
   its `ZhuAlgebra hgr` module structure and scalar tower.
4. **Non-vacuity and separation witnesses**: Identifies `ZhuAlgebra` of $(\mathbb{C}, 0)$ with
   $\mathbb{C}$ (`zhuIdeal = ⊥`, `AlgEquiv`, active singular-subspace witness) and proves on
   $(\mathbb{C}[X], 0)$ with Euler grading that $X \in O(V)$, `zhuMk 1 = 1 ≠ 0`, `zhuIdeal ≠ ⊥`.

## Main declarations
- `VertexAlgebra.{zhuCirc,zhuStar,zhuIdeal}`: Zhu operations, ideal $O(V)$, shifted-pole
  membership, skew-symmetry, commutator, two-sided ideal closure, associativity, and centrality.
- `VertexAlgebra.{ZhuAlgebra,zhuEquiv,zhuMk}`: associative unital $K$-algebra $A(V) = V / O(V)$.
- `VertexAlgebra.{singularSubmodule,moduleZeroMode,zhuActionHom}`: singular subspace $\Omega(M)$ and
  its canonical `ZhuAlgebra hgr`-module action.
- Witnesses on $(\mathbb{C}, 0)$ and $(\mathbb{C}[X], 0)$ with Euler grading.

## References

* Masahiko Miyamoto, *Rationality of holomorphic vertex operator algebras*, arXiv:2303.12268
  (2023) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open Finset TauCeti TauCeti.FormalVertexAxioms VertexOperator
open scoped DirectSum VertexOperator

namespace VertexAlgebra
open PaperLib.Algebra.Vertex
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Internal direct-sum, cutoff, binomial, and Borcherds helpers -/
section InternalHelpers
private lemma finsum_eq_sum_range_of_vanish {M : Type*} [AddCommGroup M] (f : ℕ → M) {K : ℕ}
    (hf : ∀ i : ℕ, K ≤ i → f i = 0) : ∑ᶠ i : ℕ, f i = ∑ i ∈ range K, f i :=
  finsum_eq_sum_of_support_subset f fun i hi ↦ by
    rw [mem_coe, mem_range]; by_contra! hge; exact hi (hf i hge)

private def extendByWeight {K V P : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup P] [Module K P] {weight : ℤ → Submodule K V}
    (h : DirectSum.IsInternal weight) (f : ∀ k : ℤ, weight k →ₗ[K] P) : V →ₗ[K] P :=
  DirectSum.toModule K ℤ P f ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap weight) h).symm.toLinearMap

private lemma extendByWeight_of_mem {K V P : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup P] [Module K P] {weight : ℤ → Submodule K V}
    (h : DirectSum.IsInternal weight) (f : ∀ k : ℤ, weight k →ₗ[K] P)
    {k : ℤ} {a : V} (ha : a ∈ weight k) : extendByWeight h f a = f k ⟨a, ha⟩ := by
  have hsymm : (LinearEquiv.ofBijective (DirectSum.coeLinearMap weight) h).symm a =
      DirectSum.lof K ℤ (fun i ↦ weight i) k ⟨a, ha⟩ :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap weight) h).injective <| by
      rw [LinearEquiv.apply_symm_apply]
      exact (DirectSum.coeLinearMap_lof (fun i ↦ weight i) k ⟨a, ha⟩).symm
  rw [extendByWeight, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsymm,
      DirectSum.toModule_lof]

private lemma forall_mem_of_linear_weight {K V P : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup P] [Module K P] {weight : ℤ → Submodule K V} (h : DirectSum.IsInternal weight)
    (S : Submodule K P) (f : V →ₗ[K] P) (hf : ∀ k : ℤ, ∀ a ∈ weight k, f a ∈ S) (a : V) :
    f a ∈ S := (show (⊤ : Submodule K V) ≤ S.comap f by
    rw [← h.submodule_iSup_eq_top]; exact iSup_le fun k x hx ↦ hf k x hx) Submodule.mem_top

private lemma forall_mem_of_bilin_weight {K V P : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup P] [Module K P] {weight : ℤ → Submodule K V} (h : DirectSum.IsInternal weight)
    (S : Submodule K P) (B : V →ₗ[K] V →ₗ[K] P)
    (hB : ∀ k l : ℤ, ∀ a ∈ weight k, ∀ b ∈ weight l, B a b ∈ S) (a b : V) : B a b ∈ S :=
  forall_mem_of_linear_weight h S (B.flip b)
    (fun k x hx ↦ forall_mem_of_linear_weight h S (B x) (fun l y hy ↦ hB k l x hx y hy) b) a

private lemma linearMap_eq_of_mem_weight {K V P : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup P] [Module K P] {weight : ℤ → Submodule K V} (h : DirectSum.IsInternal weight)
    {f g : V →ₗ[K] P} (hfg : ∀ k : ℤ, ∀ a ∈ weight k, f a = g a) : f = g := by
  ext a
  have ha := forall_mem_of_linear_weight h (⊥ : Submodule K P) (f - g) (fun k x hx ↦ by
    rw [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero]; exact hfg k x hx) a
  rwa [Submodule.mem_bot, LinearMap.sub_apply, sub_eq_zero] at ha

private lemma zsmul_mem_submodule {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (S : Submodule K V) (z : ℤ) {x : V} (hx : x ∈ S) : z • x ∈ S := by
  rw [← Int.cast_smul_eq_zsmul K]; exact S.smul_mem (z : K) hx

private lemma sum_range_antidiag_general {M : Type*} [AddCommGroup M] (c : ℕ → ℕ → ℤ) (f : ℕ → M)
    {T : ℕ} (hf : ∀ t : ℕ, T ≤ t → f t = 0) : ∑ u ∈ range T, ∑ p ∈ range T, c u p • f (u + p) =
      ∑ t ∈ range T, (∑ up ∈ HasAntidiagonal.antidiagonal t, c up.1 up.2) • f t := by
  rw [← sum_product', ← sum_filter_add_sum_filter_not (range T ×ˢ range T)
    (fun x : ℕ × ℕ ↦ x.1 + x.2 < T)]
  have htail : ∑ x ∈ (range T ×ˢ range T).filter (fun x : ℕ × ℕ ↦ ¬ x.1 + x.2 < T),
      c x.1 x.2 • f (x.1 + x.2) = 0 :=
    sum_eq_zero fun x hx ↦ by rw [mem_filter, not_lt] at hx; rw [hf _ hx.2, smul_zero]
  rw [htail, add_zero]
  have hrhs : ∑ t ∈ range T, (∑ up ∈ HasAntidiagonal.antidiagonal t, c up.1 up.2) • f t =
      ∑ x ∈ (range T).sigma (fun t ↦ HasAntidiagonal.antidiagonal t),
        c x.2.1 x.2.2 • f (x.2.1 + x.2.2) := by
    rw [sum_sigma]; refine sum_congr rfl fun t _ ↦ ?_
    rw [sum_smul]; exact sum_congr rfl fun up hup ↦ by rw [HasAntidiagonal.mem_antidiagonal.mp hup]
  rw [hrhs]; refine sum_bij' (fun x _ ↦ ⟨x.1 + x.2, x⟩) (fun x _ ↦ x.2) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro x hx; rw [mem_filter] at hx
    exact mem_sigma.mpr ⟨mem_range.mpr hx.2, HasAntidiagonal.mem_antidiagonal.mpr rfl⟩
  · intro x hx; rcases mem_sigma.mp hx with ⟨ht, hup⟩
    rw [mem_range] at ht; rw [HasAntidiagonal.mem_antidiagonal] at hup
    rw [mem_filter, mem_product, mem_range, mem_range]; exact ⟨⟨by omega, by omega⟩, by omega⟩
  · intro _ _; rfl
  · intro x hx; rcases mem_sigma.mp hx with ⟨_, hup⟩
    exact Sigma.ext (HasAntidiagonal.mem_antidiagonal.mp hup) (heq_of_eq rfl)

private lemma sum_range_shift_choose_vandermonde {M : Type*} [AddCommGroup M]
    (k l : ℤ) (s I J T : ℕ) (hI : s + T ≤ I) (hJ : T ≤ J) (f : ℕ → M)
    (hf : ∀ t : ℕ, T ≤ t → f t = 0) : ∑ i ∈ range I, ∑ j ∈ range J,
        (if s ≤ i then Ring.choose (k - s) (i - s) else 0) • Ring.choose l j • f (i - s + j) =
      ∑ t ∈ range T, Ring.choose (k - s + l) t • f t := by
  rw [← sum_filter_add_sum_filter_not (range I) (fun i ↦ s ≤ i ∧ i < s + T)]
  have hdrop : ∑ i ∈ (range I).filter (fun i ↦ ¬ (s ≤ i ∧ i < s + T)), ∑ j ∈ range J,
      (if s ≤ i then Ring.choose (k - s) (i - s) else 0) • Ring.choose l j • f (i - s + j) = 0 :=
    sum_eq_zero fun i hi ↦ sum_eq_zero fun j _ ↦ by
      rw [mem_filter] at hi; by_cases hsi : s ≤ i
      · rw [hf (i - s + j) (by omega), smul_zero, smul_zero]
      · simp [hsi]
  rw [hdrop, add_zero]
  have hreidx : ∑ i ∈ (range I).filter (fun i ↦ s ≤ i ∧ i < s + T), ∑ j ∈ range J,
        (if s ≤ i then Ring.choose (k - s) (i - s) else 0) • Ring.choose l j • f (i - s + j) =
      ∑ u ∈ range T, ∑ j ∈ range T, (Ring.choose (k - s) u * Ring.choose l j) • f (u + j) := by
    refine sum_bij' (fun i _ ↦ i - s) (fun u _ ↦ u + s) ?_ ?_ ?_ ?_ ?_
    · intro i hi; rw [mem_filter] at hi; rw [mem_range]; omega
    · intro u hu; rw [mem_range] at hu; rw [mem_filter, mem_range]; exact ⟨by omega, by omega⟩
    · intro i hi; rw [mem_filter] at hi; omega
    · intro u _; omega
    · intro i hi; rw [mem_filter] at hi; simp only [hi.2.1, ↓reduceIte]; symm
      exact (sum_subset (range_mono hJ) fun j _ hj ↦ by
        rw [mem_range, not_lt] at hj; rw [hf (i - s + j) (by omega), smul_zero]).trans
        (sum_congr rfl fun _ _ ↦ mul_smul _ _ _)
  rw [hreidx, sum_range_antidiag_general _ f hf]
  exact sum_congr rfl fun t _ ↦ by rw [← Ring.add_choose_eq t (Commute.all (k - s) l)]

private lemma neg_one_pow_mul_self (n : ℕ) : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
  rw [← pow_add, ← two_mul, (even_two_mul n).neg_one_pow]

private lemma ring_choose_mul_choose_nat (k : ℤ) {i p : ℕ} (hpi : p ≤ i) :
    Ring.choose k i * (i.choose p : ℤ) = Ring.choose k p * Ring.choose (k - p) (i - p) := by
  have h := Ring.choose_smul_choose k hpi; rwa [nsmul_eq_mul, mul_comm] at h

private lemma sum_antidiagonal_skew_choose (k l : ℤ) (s : ℕ) :
    ∑ jr ∈ HasAntidiagonal.antidiagonal s,
        (-1 : ℤ) ^ jr.1 * Ring.choose k jr.1 * Ring.choose (k + l - jr.1 - 1) jr.2 =
      Ring.choose (l - 1) s := by
  have hneg_id (z : ℤ) (n : ℕ) :
      Ring.choose (-z) n = (-1 : ℤ) ^ n * Ring.choose (z + n - 1) n := by
    have h := Ring.choose_neg z n
    rwa [Units.smul_def, zsmul_eq_mul, Int.coe_negOnePow_natCast] at h
  have hterm : ∀ jr ∈ HasAntidiagonal.antidiagonal s,
      (-1 : ℤ) ^ jr.1 * Ring.choose k jr.1 * Ring.choose (k + l - jr.1 - 1) jr.2 =
        (-1 : ℤ) ^ s * (Ring.choose k jr.1 * Ring.choose ((s : ℤ) - k - l) jr.2) := by
    intro jr hjr; have hsum : jr.1 + jr.2 = s := HasAntidiagonal.mem_antidiagonal.mp hjr
    have hneg := hneg_id (k + l - (s : ℤ)) jr.2
    rw [show -(k + l - (s : ℤ)) = (s : ℤ) - k - l by ring,
      show k + l - (s : ℤ) + (jr.2 : ℤ) - 1 = k + l - (jr.1 : ℤ) - 1 by omega] at hneg
    have hneg' : Ring.choose (k + l - (jr.1 : ℤ) - 1) jr.2 =
        (-1 : ℤ) ^ jr.2 * Ring.choose ((s : ℤ) - k - l) jr.2 := by
      rw [hneg, ← mul_assoc, neg_one_pow_mul_self, one_mul]
    rw [hneg', ← hsum, pow_add]; ring
  rw [sum_congr rfl hterm, ← mul_sum, ← Ring.add_choose_eq s (Commute.all k ((s : ℤ) - k - l)),
    show k + ((s : ℤ) - k - l) = -(l - (s : ℤ)) by ring, hneg_id, ← mul_assoc,
    neg_one_pow_mul_self, one_mul, show l - (s : ℤ) + (s : ℤ) - 1 = l - 1 by ring]

private lemma finsum_choose_eq_sum {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A : FormalVertexAxioms K V) (k m : ℤ) (a b : V) {M : ℕ}
    (hM : ∀ j : ℕ, M ≤ j → ((A.field a)[[j + m]]) b = 0) :
    ∑ᶠ j : ℕ, Ring.choose k j • ((A.field a)[[j + m]]) b =
      ∑ j ∈ range M, Ring.choose k j • ((A.field a)[[j + m]]) b :=
  finsum_eq_sum_range_of_vanish (K := M) _ fun j hj ↦ by rw [hM j hj, smul_zero]

private def zhuBinomRight {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A : FormalVertexAxioms K V) (k m : ℤ) (a : V) : V →ₗ[K] V where
  toFun b := ∑ᶠ j : ℕ, Ring.choose k j • ((A.field a)[[j + m]]) b
  map_add' b₁ b₂ := by
    obtain ⟨N₁, hN₁⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero b₁
    obtain ⟨N₂, hN₂⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero b₂
    let M := max N₁ N₂ + m.natAbs
    rw [finsum_choose_eq_sum A k m a (b₁ + b₂) (M := M) (fun n hn ↦ by
          rw [map_add, hN₁ _ (by omega), hN₂ _ (by omega), add_zero]),
      finsum_choose_eq_sum A k m a b₁ (M := M) (fun _ _ ↦ hN₁ _ (by omega)),
      finsum_choose_eq_sum A k m a b₂ (M := M) (fun _ _ ↦ hN₂ _ (by omega)), ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by rw [map_add, smul_add]
  map_smul' r b := by
    obtain ⟨N, hN⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero b; simp only [RingHom.id_apply]
    rw [finsum_choose_eq_sum A k m a (r • b) (M := N + m.natAbs)
          (fun _ _ ↦ by rw [map_smul, hN _ (by omega), smul_zero]),
      finsum_choose_eq_sum A k m a b (M := N + m.natAbs) (fun _ _ ↦ hN _ (by omega)), smul_sum]
    exact sum_congr rfl fun _ _ ↦ by rw [map_smul, smul_comm]

private lemma zhuBinomRight_apply {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A : FormalVertexAxioms K V) (k m : ℤ) (a b : V) :
    zhuBinomRight A k m a b = ∑ᶠ j : ℕ, Ring.choose k j • ((A.field a)[[j + m]]) b := by rfl

private def zhuBinomOp {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A : FormalVertexAxioms K V) (k m : ℤ) : V →ₗ[K] V →ₗ[K] V where
  toFun := zhuBinomRight A k m
  map_add' a₁ a₂ := by
    ext b; obtain ⟨N₁, hN₁⟩ := (A.field a₁).exists_forall_ncoeff_apply_eq_zero b
    obtain ⟨N₂, hN₂⟩ := (A.field a₂).exists_forall_ncoeff_apply_eq_zero b
    let M := max N₁ N₂ + m.natAbs; simp only [LinearMap.add_apply, zhuBinomRight_apply]
    rw [finsum_choose_eq_sum A k m (a₁ + a₂) b (M := M) (fun _ _ ↦ by
          rw [map_add, map_add, Pi.add_apply, LinearMap.add_apply, hN₁ _ (by omega),
            hN₂ _ (by omega), add_zero]),
      finsum_choose_eq_sum A k m a₁ b (M := M) (fun _ _ ↦ hN₁ _ (by omega)),
      finsum_choose_eq_sum A k m a₂ b (M := M) (fun _ _ ↦ hN₂ _ (by omega)), ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by
      rw [map_add, map_add, Pi.add_apply, LinearMap.add_apply, smul_add]
  map_smul' r a := by
    ext b; obtain ⟨N, hN⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero b
    simp only [RingHom.id_apply, LinearMap.smul_apply, zhuBinomRight_apply]
    rw [finsum_choose_eq_sum A k m (r • a) b (M := N + m.natAbs) (fun _ _ ↦ by
          rw [map_smul, map_smul, Pi.smul_apply, LinearMap.smul_apply, hN _ (by omega), smul_zero]),
      finsum_choose_eq_sum A k m a b (M := N + m.natAbs) (fun _ _ ↦ hN _ (by omega)), smul_sum]
    exact sum_congr rfl fun _ _ ↦ by
      rw [map_smul, map_smul, Pi.smul_apply, LinearMap.smul_apply, smul_comm]

private lemma zhuBinom_succ_left {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (A : FormalVertexAxioms K V) (a b : V) (k m : ℤ) :
    (∑ᶠ j : ℕ, Ring.choose (k + 1) j • ((A.field a)[[j + m]]) b) =
      (∑ᶠ j : ℕ, Ring.choose k j • ((A.field a)[[j + m]]) b) +
      (∑ᶠ j : ℕ, Ring.choose k j • ((A.field a)[[j + (m + 1)]]) b) := by
  obtain ⟨N, hN⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero b; let M := N + m.natAbs + 2
  rw [finsum_eq_sum_range_of_vanish (K := M + 1) _ (fun j hj ↦ by rw [hN _ (by omega), smul_zero]),
    finsum_eq_sum_range_of_vanish (K := M + 1) _ (fun j hj ↦ by rw [hN _ (by omega), smul_zero]),
    finsum_eq_sum_range_of_vanish (K := M) _ (fun j hj ↦ by rw [hN _ (by omega), smul_zero]),
    sum_range_succ' _ M, sum_range_succ' _ M]
  simp only [Nat.cast_zero, Ring.choose_zero_right, one_smul]
  have htail : ∑ j ∈ range M, Ring.choose (k + 1) (j + 1) • ((A.field a)[[↑(j + 1) + m]]) b =
      (∑ j ∈ range M, Ring.choose k (j + 1) • ((A.field a)[[↑(j + 1) + m]]) b) +
      ∑ j ∈ range M, Ring.choose k j • ((A.field a)[[j + (m + 1)]]) b := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun j _ ↦ ?_
    rw [Ring.choose_succ_succ, add_smul, show (↑(j + 1) : ℤ) + m = j + (m + 1) by omega, add_comm]
  rw [htail]; abel

private lemma finsum_triple_swap {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (I J P : ℕ) (g a b : ℕ → ℤ) (F : ℕ → ℕ → V →ₗ[K] V) (v : ℕ → ℕ → V)
    (hv : ∀ i p, I ≤ i ∨ P ≤ p → v i p = 0) (hF : ∀ i j p, J ≤ j → F i j (v i p) = 0) :
    ∑ᶠ i : ℕ, g i • (∑ᶠ j : ℕ, a j • F i j (∑ᶠ p : ℕ, b p • v i p)) =
      ∑ j ∈ range J, ∑ p ∈ range P, a j • b p • ∑ i ∈ range I, g i • F i j (v i p) := by
  rw [finsum_eq_sum_range_of_vanish (K := I) _ (fun i hi ↦ by
    have hv0 : (∑ᶠ p : ℕ, b p • v i p) = 0 :=
      finsum_eq_zero_of_forall_eq_zero fun p ↦ by rw [hv i p (Or.inl hi), smul_zero]
    rw [hv0, finsum_eq_zero_of_forall_eq_zero (fun _ ↦ by rw [map_zero, smul_zero]), smul_zero])]
  have hstep : ∑ i ∈ range I, g i • (∑ᶠ j : ℕ, a j • F i j (∑ᶠ p : ℕ, b p • v i p)) =
      ∑ i ∈ range I, ∑ j ∈ range J, ∑ p ∈ range P, a j • b p • g i • F i j (v i p) := by
    refine sum_congr rfl fun i _ ↦ ?_
    have hp : (∑ᶠ p : ℕ, b p • v i p) = ∑ p ∈ range P, b p • v i p :=
      finsum_eq_sum_range_of_vanish (K := P) _ (fun p hp ↦ by rw [hv i p (Or.inr hp), smul_zero])
    rw [hp, finsum_eq_sum_range_of_vanish (K := J) _ (fun j hj ↦ by
      rw [map_sum, sum_eq_zero (fun p _ ↦ by rw [map_zsmul, hF i j p hj, smul_zero]), smul_zero]),
      smul_sum]
    refine sum_congr rfl fun j _ ↦ ?_; rw [map_sum, smul_sum, smul_sum]
    exact sum_congr rfl fun p _ ↦ by rw [map_zsmul]; simp only [← mul_smul]; congr 1; ring
  rw [hstep, sum_comm]; refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_comm]; exact sum_congr rfl fun _ _ ↦ by simp only [smul_sum]

private lemma borcherds_zhu_master {K V : Type*} [Field K] [CharZero K] [AddCommGroup V]
    [Module K V] (A : FormalVertexAxioms K V) (a b c : V) (k l q n₀ : ℤ) :
    ∑ᶠ i : ℕ, Ring.choose k i • (∑ᶠ t : ℕ, Ring.choose (k + l - i) t •
        ((A.field (((A.field a)[[q + i]]) b))[[t + n₀]]) c) =
      (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose q i •
        (∑ᶠ j : ℕ, Ring.choose k j • ((A.field a)[[j + q - i]])
          (∑ᶠ p : ℕ, Ring.choose l p • ((A.field b)[[p + n₀ + i]]) c))) -
      ∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose q i • (q.negOnePow : ℤ) •
        (∑ᶠ p : ℕ, Ring.choose l p • ((A.field b)[[p + n₀ + q - i]])
          (∑ᶠ j : ℕ, Ring.choose k j • ((A.field a)[[j + i]]) c)) := by
  classical
  obtain ⟨Nab, hNab⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero b
  obtain ⟨Nb, hNb⟩ := (A.field b).exists_forall_ncoeff_apply_eq_zero c
  obtain ⟨Na, hNa⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero c
  let I₀ := Nab + q.natAbs; let P₁ := Nb + n₀.natAbs; let I := max I₀ (max P₁ Na)
  have hT_ex := fun i : ℕ ↦
    (A.field (((A.field a)[[q + i]]) b)).exists_forall_ncoeff_apply_eq_zero c
  have hJ_ex := fun u : ℕ ↦
    (A.field a).exists_forall_ncoeff_apply_eq_zero (((A.field b)[[u + n₀]]) c)
  have hP_ex := fun u : ℕ ↦ (A.field b).exists_forall_ncoeff_apply_eq_zero (((A.field a)[[u]]) c)
  let fT : ℕ → ℕ := fun i ↦ (hT_ex i).choose; let fJ : ℕ → ℕ := fun u ↦ (hJ_ex u).choose
  let fP : ℕ → ℕ := fun u ↦ (hP_ex u).choose
  let T := (range I).sup fT + n₀.natAbs; let J₁ := (range P₁).sup fJ + q.natAbs + P₁
  let P₂ := (range Na).sup fP + n₀.natAbs + q.natAbs + Na
  let J := max J₁ (max Na (T + I)); let P := max P₁ (max P₂ T)
  have hT (i t : ℕ) (hi : i < I) (ht : T ≤ t) :
      ((A.field (((A.field a)[[q + i]]) b))[[t + n₀]]) c = 0 := by
    have hle : (hT_ex i).choose ≤ (range I).sup fT := le_sup (f := fT) (mem_range.mpr hi)
    exact (hT_ex i).choose_spec _ (by omega)
  have hJ₁ (i j p : ℕ) (hj : J ≤ j) :
      ((A.field a)[[j + q - i]]) (((A.field b)[[p + n₀ + i]]) c) = 0 := by
    by_cases hpi : P₁ ≤ p + i
    · rw [hNb _ (by omega), map_zero]
    · push Not at hpi
      have hle : (hJ_ex (p + i)).choose ≤ (range P₁).sup fJ := le_sup (f := fJ) (mem_range.mpr hpi)
      rw [show (p : ℤ) + n₀ + i = ↑(p + i) + n₀ by omega]
      exact (hJ_ex (p + i)).choose_spec _ (by omega)
  have hP₂ (i p j : ℕ) (hp : P ≤ p) :
      ((A.field b)[[p + n₀ + q - i]]) (((A.field a)[[j + i]]) c) = 0 := by
    by_cases hji : Na ≤ j + i
    · rw [hNa _ (by omega), map_zero]
    · push Not at hji
      have hle : (hP_ex (j + i)).choose ≤ (range Na).sup fP := le_sup (f := fP) (mem_range.mpr hji)
      rw [show (j : ℤ) + i = ↑(j + i) by omega]; exact (hP_ex (j + i)).choose_spec _ (by omega)
  have hsum_borch : ∑ j ∈ range J, ∑ p ∈ range P, Ring.choose k j • Ring.choose l p •
          (∑ i ∈ range I, Ring.choose (j : ℤ) i •
            ((A.field (((A.field a)[[q + i]]) b))[[(j : ℤ) + (p + n₀) - i]]) c) =
        (∑ j ∈ range J, ∑ p ∈ range P, Ring.choose k j • Ring.choose l p •
          (∑ i ∈ range I, ((-1 : ℤ) ^ i * Ring.choose q i) •
            ((A.field a)[[j + q - i]]) (((A.field b)[[p + n₀ + i]]) c))) -
        ∑ j ∈ range J, ∑ p ∈ range P, Ring.choose k j • Ring.choose l p •
          (∑ i ∈ range I, ((-1 : ℤ) ^ i * (Ring.choose q i * (q.negOnePow : ℤ))) •
            ((A.field b)[[p + n₀ + q - i]]) (((A.field a)[[j + i]]) c)) := by
    rw [← sum_sub_distrib]; refine sum_congr rfl fun j _ ↦ ?_
    rw [← sum_sub_distrib]; refine sum_congr rfl fun p _ ↦ ?_; rw [← smul_sub, ← smul_sub]; congr 2
    have hb := A.borcherds_identity a b c j (p + n₀) q
    rw [finsum_eq_sum_range_of_vanish (K := I) _ (fun i hi ↦ by
          rw [hNab _ (by omega), map_zero, map_zero, Pi.zero_apply, LinearMap.zero_apply,
            smul_zero]), finsum_eq_sum_range_of_vanish (K := I) _
        (fun i hi ↦ by rw [hNb _ (by omega), map_zero, smul_zero, smul_zero]),
      finsum_eq_sum_range_of_vanish (K := I) _
        (fun i hi ↦ by rw [hNa _ (by omega), map_zero, smul_zero, smul_zero, smul_zero])] at hb
    simpa only [mul_smul] using hb
  have hlhs_fin : (∑ᶠ i : ℕ, Ring.choose k i • (∑ᶠ t : ℕ, Ring.choose (k + l - i) t •
          ((A.field (((A.field a)[[q + i]]) b))[[t + n₀]]) c)) =
        ∑ i ∈ range I, Ring.choose k i • (∑ t ∈ range T, Ring.choose (k + l - i) t •
          ((A.field (((A.field a)[[q + i]]) b))[[t + n₀]]) c) := by
    rw [finsum_eq_sum_range_of_vanish (K := I) _ (fun i hi ↦ by
      rw [finsum_eq_zero_of_forall_eq_zero (fun _ ↦ by
        rw [hNab _ (by omega), map_zero, map_zero, Pi.zero_apply, LinearMap.zero_apply, smul_zero]),
        smul_zero])]
    exact sum_congr rfl fun i hi ↦ congrArg _ (finsum_eq_sum_range_of_vanish (K := T) _
      (fun t ht ↦ by rw [hT i t (mem_range.mp hi) ht, smul_zero]))
  have hlhs_eq : ∑ j ∈ range J, ∑ p ∈ range P, Ring.choose k j • Ring.choose l p •
          (∑ i ∈ range I, Ring.choose (j : ℤ) i •
            ((A.field (((A.field a)[[q + i]]) b))[[(j : ℤ) + (p + n₀) - i]]) c) =
        ∑ i ∈ range I, Ring.choose k i • (∑ t ∈ range T, Ring.choose (k + l - i) t •
            ((A.field (((A.field a)[[q + i]]) b))[[t + n₀]]) c) := by
    have hpush : ∀ j p : ℕ,
        Ring.choose k j • Ring.choose l p • (∑ i ∈ range I, Ring.choose (j : ℤ) i •
            ((A.field (((A.field a)[[q + i]]) b))[[(j : ℤ) + (p + n₀) - i]]) c) =
          ∑ i ∈ range I, Ring.choose k j • Ring.choose l p • Ring.choose (j : ℤ) i •
            ((A.field (((A.field a)[[q + i]]) b))[[(j : ℤ) + (p + n₀) - i]]) c :=
      fun _ _ ↦ by simp only [smul_sum]
    simp_rw [hpush]; conv_lhs => arg 2; ext j; rw [sum_comm]
    rw [sum_comm]; refine sum_congr rfl fun i hi ↦ ?_; have hiI : i < I := mem_range.mp hi
    let f : ℕ → V := fun t ↦ ((A.field (((A.field a)[[q + i]]) b))[[t + n₀]]) c
    have hshift := sum_range_shift_choose_vandermonde k l i J P T (by omega) (by omega) f
      (fun t ht ↦ hT i t hiI ht)
    have heq_in :
        ∑ j ∈ range J, ∑ p ∈ range P, Ring.choose k j • Ring.choose l p • Ring.choose (j : ℤ) i •
            ((A.field (((A.field a)[[q + i]]) b))[[(j : ℤ) + (p + n₀) - i]]) c =
          Ring.choose k i • ∑ j ∈ range J, ∑ p ∈ range P,
            (if i ≤ j then Ring.choose (k - i) (j - i) else 0) •
              Ring.choose l p • f (j - i + p) := by
      rw [smul_sum]; refine sum_congr rfl fun j _ ↦ ?_
      rw [smul_sum]; refine sum_congr rfl fun p _ ↦ ?_; by_cases hij : i ≤ j
      · simp only [hij, ↓reduceIte, f, show (j : ℤ) + (p + n₀) - i = ↑(j - i + p) + n₀ by omega]
        have hmul := ring_choose_mul_choose_nat k hij
        rw [Ring.choose_natCast, smul_comm (Ring.choose l p), smul_smul, hmul, ← smul_smul,
          smul_comm (Ring.choose (k - i) (j - i)), smul_comm (Ring.choose k i)]
      · simp only [hij, ↓reduceIte, zero_smul, smul_zero, Ring.choose_natCast,
          Nat.choose_eq_zero_of_lt (not_le.mp hij), Nat.cast_zero]
    rw [heq_in, hshift]; congr 1
    exact sum_congr rfl fun _ _ ↦ by rw [show k - (i : ℤ) + l = k + l - i by ring]
  have hrhs1 := finsum_triple_swap I J P (fun i ↦ (-1 : ℤ) ^ i * Ring.choose q i)
    (fun j ↦ Ring.choose k j) (fun p ↦ Ring.choose l p) (fun i j ↦ (A.field a)[[j + q - i]])
    (fun i p ↦ ((A.field b)[[p + n₀ + i]]) c)
    (fun i p hip ↦ hNb _ (by rcases hip with h | h <;> omega)) hJ₁
  have hrhs2 := finsum_triple_swap I P J
    (fun i ↦ (-1 : ℤ) ^ i * (Ring.choose q i * (q.negOnePow : ℤ)))
    (fun p ↦ Ring.choose l p) (fun j ↦ Ring.choose k j) (fun i p ↦ (A.field b)[[p + n₀ + q - i]])
    (fun i j ↦ ((A.field a)[[j + i]]) c)
    (fun i j hij ↦ hNa _ (by rcases hij with h | h <;> omega)) hP₂
  have hrhs2' : ∑ᶠ i : ℕ, ((-1 : ℤ) ^ i * (Ring.choose q i * (q.negOnePow : ℤ))) •
          (∑ᶠ p : ℕ, Ring.choose l p • ((A.field b)[[p + n₀ + q - i]])
            (∑ᶠ j : ℕ, Ring.choose k j • ((A.field a)[[j + i]]) c)) =
        ∑ j ∈ range J, ∑ p ∈ range P, Ring.choose k j • Ring.choose l p •
          ∑ i ∈ range I, ((-1 : ℤ) ^ i * (Ring.choose q i * (q.negOnePow : ℤ))) •
            ((A.field b)[[p + n₀ + q - i]]) (((A.field a)[[j + i]]) c) := by
    rw [hrhs2, sum_comm]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ smul_comm _ _ _
  simp only [← mul_smul]; rw [hlhs_fin, ← hlhs_eq, hsum_borch, hrhs1, hrhs2']
end InternalHelpers

/-! ### 1. Zhu's operations `zhuCirc`, `zhuStar`, and subspace `zhuIdeal` ($O(V)$) -/
section ZhuOperations
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {A : FormalVertexAxioms K V} {L0 : V →ₗ[K] V} {weight : ℤ → Submodule K V}
/-- Zhu's circle product $a \circ b = \sum_{j \ge 0} \binom{k}{j} a_{(j - 2)} b$ for homogeneous
$a \in V_{(k)}$, extended $K$-bilinearly to $V \times V$ via the internal weight decomposition. -/
def zhuCirc (hgr : A.IsGradingRestricted L0 weight) : V →ₗ[K] V →ₗ[K] V :=
  extendByWeight hgr.isInternal fun k ↦ (zhuBinomOp A k (-2)).comp (weight k).subtype

/-- Evaluation of `zhuCirc hgr` on a homogeneous state $a \in V_{(k)}$ and any $b \in V$. -/
theorem zhuCirc_of_mem_weight (hgr : A.IsGradingRestricted L0 weight) {k : ℤ} {a : V}
    (ha : a ∈ weight k) (b : V) :
    zhuCirc hgr a b = ∑ᶠ j : ℕ, Ring.choose k j • ((A.field a)[[j - 2]]) b := by
  rw [zhuCirc, extendByWeight_of_mem hgr.isInternal _ ha]; rfl

/-- Zhu's star product $a * b = \sum_{j \ge 0} \binom{k}{j} a_{(j - 1)} b$ for homogeneous
$a \in V_{(k)}$, extended $K$-bilinearly to $V \times V$ via the internal weight decomposition. -/
def zhuStar (hgr : A.IsGradingRestricted L0 weight) : V →ₗ[K] V →ₗ[K] V :=
  extendByWeight hgr.isInternal fun k ↦ (zhuBinomOp A k (-1)).comp (weight k).subtype

/-- Evaluation of `zhuStar hgr` on a homogeneous state $a \in V_{(k)}$ and any $b \in V$. -/
theorem zhuStar_of_mem_weight (hgr : A.IsGradingRestricted L0 weight) {k : ℤ} {a : V}
    (ha : a ∈ weight k) (b : V) :
    zhuStar hgr a b = ∑ᶠ j : ℕ, Ring.choose k j • ((A.field a)[[j - 1]]) b := by
  rw [zhuStar, extendByWeight_of_mem hgr.isInternal _ ha]; rfl

/-- Zhu's subspace $O(V) = \mathrm{span}_K \{a \circ b \mid a, b \in V\} \subseteq V$. -/
def zhuIdeal (hgr : A.IsGradingRestricted L0 weight) : Submodule K V :=
  Submodule.span K { x : V | ∃ a b : V, x = zhuCirc hgr a b }

/-- Definitional equation for `VertexAlgebra.zhuIdeal`. -/
lemma zhuIdeal_def (hgr : A.IsGradingRestricted L0 weight) :
    zhuIdeal hgr = Submodule.span K { x : V | ∃ a b : V, x = zhuCirc hgr a b } := by rfl

/-- Every circle product `zhuCirc hgr a b` lies in `zhuIdeal hgr`. -/
theorem zhuCirc_mem_zhuIdeal (hgr : A.IsGradingRestricted L0 weight) (a b : V) :
    zhuCirc hgr a b ∈ zhuIdeal hgr := Submodule.subset_span ⟨a, b, rfl⟩

/-- On the vacuum vector, `a ∘ |0⟩ = T a + L₀ a` for every state $a \in V$. -/
theorem zhuCirc_vacuum_right (hgr : A.IsGradingRestricted L0 weight) (a : V) :
    zhuCirc hgr a A.vacuum = A.translation a + L0 a := by
  have hlin : (zhuCirc hgr).flip A.vacuum = A.translation + L0 := by
    refine linearMap_eq_of_mem_weight hgr.isInternal fun k x hx ↦ ?_
    simp only [LinearMap.flip_apply, LinearMap.add_apply, zhuCirc_of_mem_weight hgr hx]
    rw [finsum_eq_sum_range_of_vanish (K := 2) _ (fun j hj ↦ by
      rw [A.ncoeff_field_apply_vacuum_of_nonneg x _ (by omega), smul_zero]),
      sum_range_succ, sum_range_one]
    simp only [Nat.cast_zero, zero_sub, Ring.choose_zero_right, one_smul, Nat.cast_one,
      show (1 : ℤ) - 2 = -1 by omega, Ring.choose_one_right,
      A.ncoeff_neg_one_field_apply_vacuum, ← A.translation_apply, hgr.eigenspace k hx,
      Int.cast_smul_eq_zsmul K]
  simpa using LinearMap.congr_fun hlin a

/-- For every state $a \in V$, $T a + L_0 a \in O(V)$. -/
theorem translation_add_L0_mem_zhuIdeal (hgr : A.IsGradingRestricted L0 weight) (a : V) :
    A.translation a + L0 a ∈ zhuIdeal hgr := by
  rw [← zhuCirc_vacuum_right hgr a]; exact zhuCirc_mem_zhuIdeal hgr a A.vacuum

@[simp] theorem zhuStar_vacuum_left (hgr : A.IsGradingRestricted L0 weight) (b : V) :
    zhuStar hgr A.vacuum b = b := by
  rw [zhuStar_of_mem_weight hgr hgr.vacuum_mem,
    finsum_eq_sum_range_of_vanish (K := 1) _ (fun j hj ↦ by
      rw [A.ncoeff_field_vacuum_of_ne (by omega), LinearMap.zero_apply, smul_zero]), sum_range_one]
  simp

@[simp] theorem zhuStar_vacuum_right (hgr : A.IsGradingRestricted L0 weight) (a : V) :
    zhuStar hgr a A.vacuum = a := by
  have hlin : (zhuStar hgr).flip A.vacuum = LinearMap.id := by
    refine linearMap_eq_of_mem_weight hgr.isInternal fun k x hx ↦ ?_
    simp only [LinearMap.flip_apply, LinearMap.id_apply, zhuStar_of_mem_weight hgr hx]
    rw [finsum_eq_sum_range_of_vanish (K := 1) _ (fun j hj ↦ by
      rw [A.ncoeff_field_apply_vacuum_of_nonneg x _ (by omega), smul_zero]), sum_range_one]; simp
  simpa using LinearMap.congr_fun hlin a

/-- Right-unit congruence for the vacuum vector modulo `zhuIdeal hgr`: `a * |0⟩ - a ∈ O(V)`. -/
theorem zhuStar_vacuum_right_sub_mem_zhuIdeal (hgr : A.IsGradingRestricted L0 weight) (a : V) :
    zhuStar hgr a A.vacuum - a ∈ zhuIdeal hgr := by
  rw [zhuStar_vacuum_right, sub_self]; exact Submodule.zero_mem _

private lemma translation_pow_mem_weight (hgr : A.IsGradingRestricted L0 weight) :
    ∀ (r : ℕ) {w : ℤ} {x : V}, x ∈ weight w → (A.translation ^ r) x ∈ weight (w + r)
  | 0, _, _, hx => by simpa using hx
  | r + 1, w, _, hx => by
    rw [pow_succ', mul_apply_eq_comp, show w + ↑(r + 1) = (w + r) + 1 by omega]
    exact hgr.translation_mem (translation_pow_mem_weight hgr r hx)

private lemma finsum_mem_zhuIdeal (hgr : A.IsGradingRestricted L0 weight) (f : ℕ → V)
    (hf : ∀ i : ℕ, f i ∈ zhuIdeal hgr) : ∑ᶠ i : ℕ, f i ∈ zhuIdeal hgr := by
  by_cases hfin : (Function.support f).Finite
  · rw [finsum_eq_sum f hfin]; exact (zhuIdeal hgr).sum_mem fun i _ ↦ hf i
  · rw [finsum_of_infinite_support hfin]; exact Submodule.zero_mem _
end ZhuOperations
section ZhuIdentities
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  {A : FormalVertexAxioms K V} {L0 : V →ₗ[K] V} {weight : ℤ → Submodule K V}
/-- Every conformal vector $\omega$ lies in the weight-$2$ subspace of any grading-restricted
decomposition for $L_0 = \omega_{(1)}$ over a characteristic-zero field. -/
theorem mem_weight_two_of_isConformalVector {ω : V} {c : K} (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight) : ω ∈ weight 2 :=
  (hgr.mem_weight_iff 2 ω).mpr (by simpa [virasoroMode_apply] using hω.ncoeff_one_apply_self)

private lemma zhuCirc_shift_zero_mem_zhuIdeal (hgr : A.IsGradingRestricted L0 weight) (m : ℕ) :
    ∀ {k : ℤ} {a : V}, a ∈ weight k → ∀ b : V,
      ∑ᶠ j : ℕ, Ring.choose k j • ((A.field a)[[j - 2 - m]]) b ∈ zhuIdeal hgr := by
  induction m with
  | zero => intro k a ha b; simpa [zhuCirc_of_mem_weight hgr ha] using zhuCirc_mem_zhuIdeal hgr a b
  | succ m ih =>
    intro k a ha b; have h1 := ih (hgr.translation_mem ha) b; have h2 := ih ha b
    obtain ⟨N, hN⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero b; let M := N + m + 4
    have hTa_eq :
        (∑ᶠ j : ℕ, Ring.choose (k + 1) j • ((A.field (A.translation a))[[j - 2 - m]]) b) =
          (2 + m : ℤ) • (∑ᶠ j : ℕ, Ring.choose k j • ((A.field a)[[j - 2 - ↑(m + 1)]]) b) +
          ((m : ℤ) + 1 - k) • (∑ᶠ j : ℕ, Ring.choose k j • ((A.field a)[[j - 2 - m]]) b) := by
      rw [finsum_eq_sum_range_of_vanish (K := M + 1) _ (fun j hj ↦ by
            rw [A.ncoeff_field_translation, LinearMap.smul_apply, hN _ (by omega), smul_zero,
              smul_zero]), finsum_eq_sum_range_of_vanish (K := M + 1) _
          (fun j hj ↦ by rw [hN _ (by omega), smul_zero]), finsum_eq_sum_range_of_vanish (K := M) _
          (fun j hj ↦ by rw [hN _ (by omega), smul_zero]),
        sum_range_succ' _ M, sum_range_succ' _ M, smul_add, smul_sum, smul_sum]
      simp only [Nat.cast_zero, Ring.choose_zero_right, one_smul, A.ncoeff_field_translation,
        LinearMap.smul_apply]
      rw [show -((0 : ℤ) - 2 - m) = 2 + m by omega,
        show (0 : ℤ) - 2 - m - 1 = 0 - 2 - ↑(m + 1) by omega]
      have htail : ∑ j ∈ range M, Ring.choose (k + 1) (j + 1) •
              (-((↑(j + 1) : ℤ) - 2 - m)) • ((A.field a)[[↑(j + 1) - 2 - m - 1]]) b =
            (∑ j ∈ range M, (2 + m : ℤ) • Ring.choose k (j + 1) •
              ((A.field a)[[↑(j + 1) - 2 - ↑(m + 1)]]) b) +
            ∑ j ∈ range M, ((m : ℤ) + 1 - k) • Ring.choose k j • ((A.field a)[[j - 2 - m]]) b := by
        rw [← sum_add_distrib]; refine sum_congr rfl fun j _ ↦ ?_
        rw [show (↑(j + 1) : ℤ) - 2 - m - 1 = (↑(j + 1) : ℤ) - 2 - ↑(m + 1) by omega,
          show (j : ℤ) - 2 - m = (↑(j + 1) : ℤ) - 2 - ↑(m + 1) by omega,
          smul_smul, smul_smul, smul_smul, ← add_smul]; congr 1
        have habs := Ring.choose_smul_choose (k + 1) (n := j + 1) (k := 1) (Nat.succ_pos j)
        simp only [Nat.choose_one_right, Ring.choose_one_right, Nat.add_sub_cancel, nsmul_eq_mul,
          Nat.cast_one, add_sub_cancel_right] at habs
        have h1 : ((j : ℤ) + 1) * Ring.choose (k + 1) (j + 1) = (k + 1) * Ring.choose k j := by
          simpa [Nat.cast_add, Nat.cast_one] using habs
        rw [show -((↑(j + 1) : ℤ) - 2 - m) = (2 + m : ℤ) - (j + 1) by omega]
        linear_combination -h1 + (2 + (m : ℤ)) * Ring.choose_succ_succ k j
      rw [htail]; abel
    have hmul_mem : (2 + m : ℤ) •
        (∑ᶠ j : ℕ, Ring.choose k j • ((A.field a)[[j - 2 - ↑(m + 1)]]) b) ∈ zhuIdeal hgr := by
      have hsub := (zhuIdeal hgr).sub_mem h1 (zsmul_mem_submodule _ ((m : ℤ) + 1 - k) h2)
      rwa [hTa_eq, add_sub_cancel_right] at hsub
    have hne : ((2 + m : ℤ) : K) ≠ 0 := by exact_mod_cast (show (2 + m : ℤ) ≠ 0 by omega)
    have hinv := (zhuIdeal hgr).smul_mem (((2 + m : ℤ) : K)⁻¹) hmul_mem
    rwa [← Int.cast_smul_eq_zsmul K, smul_smul, inv_mul_cancel₀ hne, one_smul] at hinv

/-- **Shifted-pole Zhu subspace membership**: for any homogeneous $a \in V_{(k)}$, $b \in V$, and
$n \le m$, $\sum_{j \ge 0} \binom{k + n}{j} a_{(j - 2 - m)} b \in O(V)$. -/
theorem zhuCirc_shift_mem_zhuIdeal (hgr : A.IsGradingRestricted L0 weight) {k : ℤ} {a : V}
    (ha : a ∈ weight k) (b : V) {m n : ℕ} (hnm : n ≤ m) :
    ∑ᶠ j : ℕ, Ring.choose (k + n : ℤ) j • ((A.field a)[[j - 2 - m]]) b ∈ zhuIdeal hgr := by
  induction n generalizing m with
  | zero => simpa using zhuCirc_shift_zero_mem_zhuIdeal hgr m ha b
  | succ n ih =>
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hpas := zhuBinom_succ_left A a b (k + n) (-2 - ↑(m' + 1)); have hpas' :
        (∑ᶠ j : ℕ, Ring.choose (k + ↑(n + 1) : ℤ) j • ((A.field a)[[j - 2 - ↑(m' + 1)]]) b) =
          (∑ᶠ j : ℕ, Ring.choose (k + n : ℤ) j • ((A.field a)[[j - 2 - ↑(m' + 1)]]) b) +
          (∑ᶠ j : ℕ, Ring.choose (k + n : ℤ) j • ((A.field a)[[j - 2 - m']]) b) := by
      simpa only [show (k + n : ℤ) + 1 = k + ↑(n + 1) by omega,
        show ∀ j : ℕ, (j : ℤ) + (-2 - ↑(m' + 1)) = j - 2 - ↑(m' + 1) by omega,
        show ∀ j : ℕ, (j : ℤ) + (-2 - ↑(m' + 1) + 1) = j - 2 - m' by omega] using hpas
    rw [hpas']; exact (zhuIdeal hgr).add_mem (ih (m := m' + 1) (by omega)) (ih (m := m') (by omega))

private lemma inv_factorial_translation_pow_sub_mem_zhuIdeal
    (hgr : A.IsGradingRestricted L0 weight) (r : ℕ) {w : ℤ} {x : V} (hx : x ∈ weight w) :
    algebraMap ℚ K (r.factorial : ℚ)⁻¹ • (A.translation ^ r) x -
        (-1 : ℤ) ^ r • Ring.choose (w + r - 1) r • x ∈ zhuIdeal hgr := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep : (A.translation ^ (r + 1)) x + ((w + r : ℤ) : K) • (A.translation ^ r) x ∈
        zhuIdeal hgr := by
      have h := translation_add_L0_mem_zhuIdeal hgr ((A.translation ^ r) x)
      rwa [← mul_apply_eq_comp, ← pow_succ', hgr.eigenspace (w + r)
        (translation_pow_mem_weight hgr r hx)] at h
    have hstep_div : algebraMap ℚ K ((r + 1).factorial : ℚ)⁻¹ • (A.translation ^ (r + 1)) x +
          (((w + r : ℤ) : K) * ((r + 1 : ℕ) : K)⁻¹) •
            (algebraMap ℚ K (r.factorial : ℚ)⁻¹ • (A.translation ^ r) x) ∈ zhuIdeal hgr := by
      have h := (zhuIdeal hgr).smul_mem (algebraMap ℚ K ((r + 1).factorial : ℚ)⁻¹) hstep
      rw [smul_add, smul_smul] at h
      have hsc : algebraMap ℚ K ((r + 1).factorial : ℚ)⁻¹ * ((w + r : ℤ) : K) =
          (((w + r : ℤ) : K) * ((r + 1 : ℕ) : K)⁻¹) * algebraMap ℚ K (r.factorial : ℚ)⁻¹ := by
        rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, map_mul, map_inv₀, map_natCast]; ring
      rwa [hsc, mul_smul] at h
    have hcomb := (zhuIdeal hgr).sub_mem hstep_div
      ((zhuIdeal hgr).smul_mem (((w + r : ℤ) : K) * ((r + 1 : ℕ) : K)⁻¹) ih)
    have hcoeff : (((w + r : ℤ) : K) * ((r + 1 : ℕ) : K)⁻¹) •
          ((-1 : ℤ) ^ r • Ring.choose (w + r - 1) r • x) =
        -((-1 : ℤ) ^ (r + 1) • Ring.choose (w + ↑(r + 1) - 1) (r + 1) • x) := by
      have habs := Ring.choose_smul_choose (w + r) (n := r + 1) (k := 1) (Nat.succ_pos r)
      simp only [Nat.choose_one_right, Ring.choose_one_right, Nat.add_sub_cancel, nsmul_eq_mul,
        Nat.cast_one] at habs
      have h1 : (((r + 1 : ℕ) : K) * ((Ring.choose (w + r) (r + 1) : ℤ) : K)) =
          ((w + r : ℤ) : K) * ((Ring.choose (w + r - 1) r : ℤ) : K) := by
        simpa [Int.cast_mul, Int.cast_natCast] using congrArg (Int.cast (R := K)) habs
      have hr0 : ((r + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
      rw [← Int.cast_smul_eq_zsmul K, ← Int.cast_smul_eq_zsmul K, ← Int.cast_smul_eq_zsmul K,
        ← Int.cast_smul_eq_zsmul K, smul_smul, smul_smul, smul_smul, ← neg_smul]; congr 1
      rw [show w + ↑(r + 1) - 1 = w + r by omega, pow_succ]; apply mul_left_cancel₀ hr0
      have hcancel : ((r + 1 : ℕ) : K) * ((r + 1 : ℕ) : K)⁻¹ = 1 := mul_inv_cancel₀ hr0; calc
        ((r + 1 : ℕ) : K) * (((w + r : ℤ) : K) * ((r + 1 : ℕ) : K)⁻¹ *
            (((-1 : ℤ) ^ r : ℤ) : K) * ((Ring.choose (w + r - 1) r : ℤ) : K))
            = (((w + r : ℤ) : K) * ((Ring.choose (w + r - 1) r : ℤ) : K)) *
                (((-1 : ℤ) ^ r : ℤ) : K) := by
              linear_combination ((w + r : ℤ) : K) * (((-1 : ℤ) ^ r : ℤ) : K) *
                ((Ring.choose (w + r - 1) r : ℤ) : K) * hcancel
        _ = ((r + 1 : ℕ) : K) * ((Ring.choose (w + r) (r + 1) : ℤ) : K) *
              (((-1 : ℤ) ^ r : ℤ) : K) := by rw [h1]
        _ = ((r + 1 : ℕ) : K) * -((((-1 : ℤ) ^ r * -1 : ℤ) : K) *
              ((Ring.choose (w + r) (r + 1) : ℤ) : K)) := by push_cast; ring
    rw [smul_sub, hcoeff, sub_neg_eq_add] at hcomb; convert hcomb using 1; abel

/-- **Zhu's skew-symmetry congruence**: for any $a \in V$ and homogeneous $b \in V_{(l)}$,
$a * b - \sum_{j \ge 0} \binom{l - 1}{j} b_{(j - 1)} a \in O(V)$. -/
theorem zhuStar_sub_symm_mem_zhuIdeal (hgr : A.IsGradingRestricted L0 weight) (a : V) {l : ℤ}
    {b : V} (hb : b ∈ weight l) : zhuStar hgr a b -
        ∑ᶠ j : ℕ, Ring.choose (l - 1) j • ((A.field b)[[j - 1]]) a ∈ zhuIdeal hgr := by
  have hlin_eq : ∀ x : V,
      zhuStar hgr x b - ∑ᶠ j : ℕ, Ring.choose (l - 1) j • ((A.field b)[[j - 1]]) x =
        ((zhuStar hgr).flip b - zhuBinomRight A (l - 1) (-1) b) x := fun x ↦ by
    simp only [LinearMap.sub_apply, LinearMap.flip_apply, zhuBinomRight_apply]; rfl
  rw [hlin_eq]; refine forall_mem_of_linear_weight hgr.isInternal (zhuIdeal hgr)
    ((zhuStar hgr).flip b - zhuBinomRight A (l - 1) (-1) b) (fun k x hx ↦ ?_) a
  rw [← hlin_eq x]; obtain ⟨Na, hNa⟩ := (A.field x).exists_forall_ncoeff_apply_eq_zero b
  obtain ⟨Nb, hNb⟩ := (A.field b).exists_forall_ncoeff_apply_eq_zero x
  let T := max (Na + 2) (Nb + 2); have hstar : zhuStar hgr x b =
      ∑ j ∈ range T, ∑ r ∈ range T, Ring.choose k j • (-1 : ℤ) ^ (j + r) •
        algebraMap ℚ K (r.factorial : ℚ)⁻¹ •
          (A.translation ^ r) (((A.field b)[[↑(j + r) - 1]]) x) := by
    rw [zhuStar_of_mem_weight hgr hx, finsum_eq_sum_range_of_vanish (K := T) _
      (fun j hj ↦ by rw [hNa _ (by omega), smul_zero])]; refine sum_congr rfl fun j _ ↦ ?_
    rw [A.ncoeff_apply_eq_sum_translation_pow x b (j - 1) (M := T) (fun r hr ↦ hNb _ (by omega)),
      smul_sum]
    exact sum_congr rfl fun r _ ↦ by
      rw [show (j : ℤ) - 1 + r + 1 = ↑(j + r) by omega, Int.coe_negOnePow_natCast,
        show (j : ℤ) - 1 + r = ↑(j + r) - 1 by omega]
  have hred : ∑ j ∈ range T, ∑ r ∈ range T, Ring.choose k j • (-1 : ℤ) ^ (j + r) •
        ((-1 : ℤ) ^ r • Ring.choose (k + l - j - 1) r • (((A.field b)[[↑(j + r) - 1]]) x)) =
      ∑ᶠ s : ℕ, Ring.choose (l - 1) s • ((A.field b)[[s - 1]]) x := by
    rw [finsum_eq_sum_range_of_vanish (K := T) _ (fun s hs ↦ by rw [hNb _ (by omega), smul_zero])]
    have hclean : ∀ j r : ℕ, Ring.choose k j • (-1 : ℤ) ^ (j + r) • (-1 : ℤ) ^ r •
            Ring.choose (k + l - j - 1) r • (((A.field b)[[↑(j + r) - 1]]) x) =
          ((-1 : ℤ) ^ j * Ring.choose k j * Ring.choose (k + l - j - 1) r) •
            (((A.field b)[[↑(j + r) - 1]]) x) := fun j r ↦ by
      rw [smul_smul, smul_smul, smul_smul]; congr 1
      have h1 : (-1 : ℤ) ^ (j + r) * (-1 : ℤ) ^ r = (-1 : ℤ) ^ j := by
        rw [pow_add, mul_assoc, neg_one_pow_mul_self, mul_one]
      linear_combination Ring.choose k j * Ring.choose (k + l - j - 1) r * h1
    simp_rw [hclean]; rw [sum_range_antidiag_general (fun j r ↦ (-1 : ℤ) ^ j * Ring.choose k j *
        Ring.choose (k + l - j - 1) r) (fun s ↦ ((A.field b)[[s - 1]]) x)
      (fun s hs ↦ hNb _ (by omega))]
    exact sum_congr rfl fun s _ ↦ by rw [sum_antidiagonal_skew_choose]
  rw [hstar, ← hred, ← sum_sub_distrib]; refine (zhuIdeal hgr).sum_mem fun j _ ↦ ?_
  rw [← sum_sub_distrib]; refine (zhuIdeal hgr).sum_mem fun r _ ↦ ?_; rw [← smul_sub, ← smul_sub]
  have hwt : ((A.field b)[[↑(j + r) - 1]]) x ∈ weight (k + l - j - r) := by
    have h := hgr.ncoeff_mem (↑(j + r) - 1) hb hx
    rwa [show l + k - (↑(j + r) - 1) - 1 = k + l - j - r by omega] at h
  have hmem := inv_factorial_translation_pow_sub_mem_zhuIdeal hgr r hwt
  rw [show k + l - (j : ℤ) - r + r - 1 = k + l - j - 1 by omega] at hmem
  exact zsmul_mem_submodule _ _ (zsmul_mem_submodule _ _ hmem)

/-- **Zhu's commutator formula modulo `O(V)`**: for homogeneous $a \in V_{(k)}$ and any $b \in V$,
$a * b - b * a - \sum_{i \ge 0} \binom{k - 1}{i} a_{(i)} b \in O(V)$. -/
theorem zhuStar_comm_sub_mem_zhuIdeal (hgr : A.IsGradingRestricted L0 weight) {k : ℤ} {a : V}
    (ha : a ∈ weight k) (b : V) : zhuStar hgr a b - zhuStar hgr b a -
        ∑ᶠ i : ℕ, Ring.choose (k - 1) i • ((A.field a)[[i]]) b ∈ zhuIdeal hgr := by
  have hsymm := (zhuIdeal hgr).neg_mem (zhuStar_sub_symm_mem_zhuIdeal hgr b ha)
  have hpas := zhuBinom_succ_left A a b (k - 1) (-1); rw [sub_add_cancel] at hpas
  have hdiff : zhuStar hgr a b = (∑ᶠ j : ℕ, Ring.choose (k - 1) j • ((A.field a)[[j - 1]]) b) +
      (∑ᶠ i : ℕ, Ring.choose (k - 1) i • ((A.field a)[[i]]) b) := by
    simpa only [zhuStar_of_mem_weight hgr ha, show ∀ j : ℕ, (j : ℤ) + (-1) = j - 1 by omega,
      show ∀ j : ℕ, (j : ℤ) + (-1 + 1) = j by omega] using hpas
  have heq : zhuStar hgr a b - zhuStar hgr b a -
        (∑ᶠ i : ℕ, Ring.choose (k - 1) i • ((A.field a)[[i]]) b) =
      -(zhuStar hgr b a - ∑ᶠ j : ℕ, Ring.choose (k - 1) j • ((A.field a)[[j - 1]]) b) := by
    rw [hdiff]; abel
  rwa [heq]

/-- **Normal-ordered product reduction modulo `O(V)`**: for $k \ge 1$ and homogeneous
$a \in V_{(k)}$,
$a_{(-1)} b \equiv b * a - \sum_{i = 0}^{k - 2} \binom{k - 1}{i + 1} a_{(i)} b \pmod{O(V)}$. -/
theorem ncoeff_neg_one_sub_zhuStar_mem_zhuIdeal (hgr : A.IsGradingRestricted L0 weight) {k : ℕ}
    (hk : 1 ≤ k) {a : V} (ha : a ∈ weight (k : ℤ)) (b : V) :
    ((A.field a)[[-1]]) b -
        (zhuStar hgr b a - ∑ i ∈ range (k - 1), (k - 1).choose (i + 1) • ((A.field a)[[i]]) b) ∈
      zhuIdeal hgr := by
  have hsymm := (zhuIdeal hgr).neg_mem (zhuStar_sub_symm_mem_zhuIdeal hgr b ha); have hsum :
      (∑ᶠ j : ℕ, Ring.choose ((k : ℤ) - 1) j • ((A.field a)[[j - 1]]) b) =
        ((A.field a)[[-1]]) b +
          ∑ i ∈ range (k - 1), (k - 1).choose (i + 1) • ((A.field a)[[i]]) b := by
    rw [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega,
      finsum_eq_sum_range_of_vanish (K := k) _ (fun j hj ↦ by
        rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]),
      show range k = range ((k - 1) + 1) by congr 1; omega, sum_range_succ']
    simp only [Ring.choose_zero_right, one_smul, Nat.cast_zero, zero_sub, add_comm]
    congr 1; exact sum_congr rfl fun i _ ↦ by
      rw [Ring.choose_natCast, natCast_zsmul, show (↑(i + 1) : ℤ) - 1 = (i : ℤ) by omega]
  have heq : ((A.field a)[[-1]]) b -
        (zhuStar hgr b a - ∑ i ∈ range (k - 1), (k - 1).choose (i + 1) • ((A.field a)[[i]]) b) =
      -(zhuStar hgr b a - ∑ᶠ j : ℕ, Ring.choose ((k : ℤ) - 1) j • ((A.field a)[[j - 1]]) b) := by
    rw [hsum]; abel
  rwa [heq]

private lemma borcherds_zhu_rhs_one_sub_mem (hgr : A.IsGradingRestricted L0 weight)
    {k l : ℤ} {a' b' : V} (ha' : a' ∈ weight k) (c : V) (n₀ : ℤ) :
    (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose (-1 : ℤ) i •
        (∑ᶠ j : ℕ, Ring.choose k j • ((A.field a')[[j + (-1) - i]])
          (∑ᶠ p : ℕ, Ring.choose l p • ((A.field b')[[p + n₀ + i]]) c))) -
      zhuStar hgr a' (∑ᶠ p : ℕ, Ring.choose l p • ((A.field b')[[p + n₀]]) c) ∈ zhuIdeal hgr := by
  obtain ⟨Nb, hNb⟩ := (A.field b').exists_forall_ncoeff_apply_eq_zero c; let M := Nb + n₀.natAbs
  rw [finsum_eq_sum_range_of_vanish (K := M + 1) _ (fun i hi ↦ by
        have hp0 : (∑ᶠ p : ℕ, Ring.choose l p • ((A.field b')[[p + n₀ + i]]) c) = 0 :=
          finsum_eq_zero_of_forall_eq_zero fun _ ↦ by rw [hNb _ (by omega), smul_zero]
        rw [hp0, finsum_eq_zero_of_forall_eq_zero (fun _ ↦ by rw [map_zero, smul_zero]),
          smul_zero, smul_zero]), sum_range_succ' _ M]
  have h0 : (-1 : ℤ) ^ 0 • Ring.choose (-1 : ℤ) 0 •
      (∑ᶠ j : ℕ, Ring.choose k j • ((A.field a')[[j + (-1) - (0 : ℕ)]])
        (∑ᶠ p : ℕ, Ring.choose l p • ((A.field b')[[p + n₀ + (0 : ℕ)]]) c)) =
      zhuStar hgr a' (∑ᶠ p : ℕ, Ring.choose l p • ((A.field b')[[p + n₀]]) c) := by
    simp only [pow_zero, Ring.choose_zero_right, one_smul, Nat.cast_zero, sub_zero, add_zero,
      zhuStar_of_mem_weight hgr ha']; rfl
  rw [h0, add_sub_cancel_right]
  refine (zhuIdeal hgr).sum_mem fun r _ ↦ zsmul_mem_submodule _ _ (zsmul_mem_submodule _ _ ?_)
  have hsh := zhuCirc_shift_mem_zhuIdeal hgr ha'
    (∑ᶠ p : ℕ, Ring.choose l p • ((A.field b')[[p + n₀ + ↑(r + 1)]]) c)
    (m := r) (n := 0) (Nat.zero_le r)
  simpa only [Nat.cast_zero, add_zero,
    show ∀ j : ℕ, (j : ℤ) - 2 - r = j + (-1) - ↑(r + 1) by omega] using hsh

private lemma borcherds_zhu_rhs_two_mem (hgr : A.IsGradingRestricted L0 weight)
    {k l : ℤ} {a' b' : V} (hb' : b' ∈ weight l) (c : V) {q n₀ : ℤ} (hqn : q + n₀ ≤ -2) :
    (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose q i • (q.negOnePow : ℤ) •
      (∑ᶠ p : ℕ, Ring.choose l p • ((A.field b')[[p + n₀ + q - i]])
        (∑ᶠ j : ℕ, Ring.choose k j • ((A.field a')[[j + i]]) c))) ∈ zhuIdeal hgr := by
  refine finsum_mem_zhuIdeal hgr _ fun i ↦
    zsmul_mem_submodule _ _ (zsmul_mem_submodule _ _ (zsmul_mem_submodule _ _ ?_))
  let d : ℕ := (-2 - (q + n₀)).toNat; have hsh := zhuCirc_shift_mem_zhuIdeal hgr hb'
    (∑ᶠ j : ℕ, Ring.choose k j • ((A.field a')[[j + i]]) c) (m := d + i) (n := 0) (Nat.zero_le _)
  simpa only [Nat.cast_zero, add_zero,
    show ∀ p : ℕ, (p : ℤ) - 2 - ↑(d + i) = p + n₀ + q - i by omega] using hsh

/-- **Left ideal closure of `O(V)`**: for all $x \in O(V)$ and $c \in V$, $x * c \in O(V)$. -/
theorem zhuStar_mem_zhuIdeal_left (hgr : A.IsGradingRestricted L0 weight) {x : V}
    (hx : x ∈ zhuIdeal hgr) (c : V) : zhuStar hgr x c ∈ zhuIdeal hgr := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add, LinearMap.add_apply]; exact (zhuIdeal hgr).add_mem h₁ h₂)
    (fun r _ _ h ↦ by rw [map_smul, LinearMap.smul_apply]; exact (zhuIdeal hgr).smul_mem r h) hx
  rintro _ ⟨a, b, rfl⟩; let B : V →ₗ[K] V →ₗ[K] V :=
    { toFun := fun u ↦ (zhuStar hgr).flip c ∘ₗ zhuCirc hgr u,
      map_add' := fun _ _ ↦ by ext _; simp, map_smul' := fun _ _ ↦ by ext _; simp }
  change B a b ∈ zhuIdeal hgr
  refine forall_mem_of_bilin_weight hgr.isInternal (zhuIdeal hgr) B (fun k l a' ha' b' hb' ↦ ?_) a b
  change zhuStar hgr (zhuCirc hgr a' b') c ∈ zhuIdeal hgr
  have hmem_n (n₀ : ℤ) (hn₀ : -2 + n₀ ≤ -2) :
      (∑ᶠ i : ℕ, Ring.choose k i • (∑ᶠ t : ℕ, Ring.choose (k + l - i) t •
        ((A.field (((A.field a')[[-2 + i]]) b'))[[t + n₀]]) c)) ∈ zhuIdeal hgr := by
    rw [borcherds_zhu_master A a' b' c k l (-2) n₀]
    refine (zhuIdeal hgr).sub_mem (finsum_mem_zhuIdeal hgr _ fun i ↦
      zsmul_mem_submodule _ _ (zsmul_mem_submodule _ _ <| by
        have hsh := zhuCirc_shift_mem_zhuIdeal hgr ha'
          (∑ᶠ p : ℕ, Ring.choose l p • ((A.field b')[[p + n₀ + i]]) c)
          (m := i) (n := 0) (Nat.zero_le i)
        simpa only [Nat.cast_zero, add_zero,
          show ∀ j : ℕ, (j : ℤ) - 2 - i = j + (-2) - i by omega] using hsh))
      (borcherds_zhu_rhs_two_mem hgr hb' c hn₀)
  obtain ⟨Nab, hNab⟩ := (A.field a').exists_forall_ncoeff_apply_eq_zero b'; let I := Nab + 2
  have hsum : zhuStar hgr (zhuCirc hgr a' b') c =
      (∑ᶠ i : ℕ, Ring.choose k i • (∑ᶠ t : ℕ, Ring.choose (k + l - i) t •
          ((A.field (((A.field a')[[-2 + i]]) b'))[[t + (-1)]]) c)) +
      (∑ᶠ i : ℕ, Ring.choose k i • (∑ᶠ t : ℕ, Ring.choose (k + l - i) t •
          ((A.field (((A.field a')[[-2 + i]]) b'))[[t + 0]]) c)) := by
    rw [zhuCirc_of_mem_weight hgr ha',
      finsum_eq_sum_range_of_vanish (K := I) _ (fun i hi ↦ by rw [hNab _ (by omega), smul_zero]),
      map_sum, LinearMap.sum_apply, finsum_eq_sum_range_of_vanish (K := I) _ (fun i hi ↦ by
        rw [hNab _ (by omega), finsum_eq_zero_of_forall_eq_zero (fun _ ↦ by simp), smul_zero]),
      finsum_eq_sum_range_of_vanish (K := I) _ (fun i hi ↦ by
        rw [hNab _ (by omega), finsum_eq_zero_of_forall_eq_zero (fun _ ↦ by simp), smul_zero]),
      ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_; rw [map_zsmul, LinearMap.smul_apply, ← smul_add]; congr 1
    have hwt : ((A.field a')[[i - 2]]) b' ∈ weight (k + l - i + 1) := by
      have h := hgr.ncoeff_mem (i - 2) ha' hb'
      rwa [show k + l - ((i : ℤ) - 2) - 1 = k + l - i + 1 by omega] at h
    rw [zhuStar_of_mem_weight hgr hwt, show (-2 : ℤ) + i = (i : ℤ) - 2 by omega]
    simpa only [show ∀ t : ℕ, (t : ℤ) + (-1) = t - 1 by omega,
      show ∀ t : ℕ, (t : ℤ) + (-1 + 1) = t + 0 by omega] using
      zhuBinom_succ_left A (((A.field a')[[i - 2]]) b') c (k + l - i) (-1)
  rw [hsum]; exact (zhuIdeal hgr).add_mem (hmem_n (-1) (by omega)) (hmem_n 0 (by omega))

/-- **Right ideal closure of `O(V)`**: for all $a \in V$ and $y \in O(V)$, $a * y \in O(V)$. -/
theorem zhuStar_mem_zhuIdeal_right (hgr : A.IsGradingRestricted L0 weight) (a : V) {y : V}
    (hy : y ∈ zhuIdeal hgr) : zhuStar hgr a y ∈ zhuIdeal hgr := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by rw [map_add]; exact (zhuIdeal hgr).add_mem h₁ h₂)
    (fun r _ _ h ↦ by rw [map_smul]; exact (zhuIdeal hgr).smul_mem r h) hy
  rintro _ ⟨b, c, rfl⟩; let B : V →ₗ[K] V →ₗ[K] V :=
    { toFun := fun u ↦ zhuStar hgr u ∘ₗ (zhuCirc hgr).flip c,
      map_add' := fun _ _ ↦ by ext _; simp, map_smul' := fun _ _ ↦ by ext _; simp }
  change B a b ∈ zhuIdeal hgr
  refine forall_mem_of_bilin_weight hgr.isInternal (zhuIdeal hgr) B (fun k l a' ha' b' hb' ↦ ?_) a b
  change zhuStar hgr a' (zhuCirc hgr b' c) ∈ zhuIdeal hgr
  have hmas := borcherds_zhu_master A a' b' c k l (-1) (-2)
  have hlhs_mem : (∑ᶠ i : ℕ, Ring.choose k i • (∑ᶠ t : ℕ, Ring.choose (k + l - i) t •
      ((A.field (((A.field a')[[-1 + i]]) b'))[[t + (-2)]]) c)) ∈ zhuIdeal hgr :=
    finsum_mem_zhuIdeal hgr _ fun i ↦ zsmul_mem_submodule _ _ <| by
      have hwt : ((A.field a')[[-1 + i]]) b' ∈ weight (k + l - i) := by
        have h := hgr.ncoeff_mem (-1 + i) ha' hb'
        rwa [show k + l - (-1 + (i : ℤ)) - 1 = k + l - i by omega] at h
      simpa only [show ∀ t : ℕ, (t : ℤ) + (-2) = t - 2 by omega] using
        (zhuCirc_of_mem_weight hgr hwt c ▸ zhuCirc_mem_zhuIdeal hgr _ c)
  have h1 := borcherds_zhu_rhs_one_sub_mem hgr (l := l) (b' := b') ha' c (-2)
  have h2 := borcherds_zhu_rhs_two_mem hgr (k := k) (a' := a') hb' c (q := -1) (n₀ := -2) (by omega)
  have hadd := (zhuIdeal hgr).add_mem (hmas ▸ hlhs_mem) h2; rw [sub_add_cancel] at hadd
  have hsub := (zhuIdeal hgr).sub_mem hadd h1; rw [sub_sub_cancel] at hsub
  simpa only [zhuCirc_of_mem_weight hgr hb', show ∀ p : ℕ, (p : ℤ) + (-2) = p - 2 by omega]
    using hsub

/-- **Associativity of Zhu's star product modulo `O(V)`**: for all $a, b, c \in V$,
$(a * b) * c - a * (b * c) \in O(V)$. -/
theorem zhuStar_assoc_sub_mem_zhuIdeal (hgr : A.IsGradingRestricted L0 weight) (a b c : V) :
    zhuStar hgr (zhuStar hgr a b) c - zhuStar hgr a (zhuStar hgr b c) ∈ zhuIdeal hgr := by
  let B : V →ₗ[K] V →ₗ[K] V :=
    { toFun := fun u ↦
        (zhuStar hgr).flip c ∘ₗ zhuStar hgr u - zhuStar hgr u ∘ₗ (zhuStar hgr).flip c,
      map_add' := fun _ _ ↦ by ext _; simp; abel, map_smul' := fun _ _ ↦ by ext _; simp [smul_sub] }
  change B a b ∈ zhuIdeal hgr
  refine forall_mem_of_bilin_weight hgr.isInternal (zhuIdeal hgr) B (fun k l a' ha' b' hb' ↦ ?_) a b
  change zhuStar hgr (zhuStar hgr a' b') c - zhuStar hgr a' (zhuStar hgr b' c) ∈ zhuIdeal hgr
  have hlhs : zhuStar hgr (zhuStar hgr a' b') c =
      ∑ᶠ i : ℕ, Ring.choose k i • (∑ᶠ t : ℕ, Ring.choose (k + l - i) t •
          ((A.field (((A.field a')[[-1 + i]]) b'))[[t + (-1)]]) c) := by
    obtain ⟨Nab, hNab⟩ := (A.field a').exists_forall_ncoeff_apply_eq_zero b'; let I := Nab + 2
    rw [zhuStar_of_mem_weight hgr ha',
      finsum_eq_sum_range_of_vanish (K := I) _ (fun i hi ↦ by rw [hNab _ (by omega), smul_zero]),
      map_sum, LinearMap.sum_apply, finsum_eq_sum_range_of_vanish (K := I) _ (fun i hi ↦ by
        rw [hNab _ (by omega), finsum_eq_zero_of_forall_eq_zero (fun _ ↦ by simp), smul_zero])]
    refine sum_congr rfl fun i _ ↦ ?_; rw [map_zsmul, LinearMap.smul_apply]; congr 1
    have hwt : ((A.field a')[[i - 1]]) b' ∈ weight (k + l - i) := by
      have h := hgr.ncoeff_mem (i - 1) ha' hb'
      rwa [show k + l - ((i : ℤ) - 1) - 1 = k + l - i by omega] at h
    rw [zhuStar_of_mem_weight hgr hwt, show (-1 : ℤ) + i = (i : ℤ) - 1 by omega]; rfl
  rw [hlhs, borcherds_zhu_master A a' b' c k l (-1) (-1), sub_right_comm]
  have h1 := borcherds_zhu_rhs_one_sub_mem hgr (l := l) (b' := b') ha' c (-1)
  have h2 := borcherds_zhu_rhs_two_mem hgr (k := k) (a' := a') hb' c (q := -1) (n₀ := -1) (by omega)
  exact (zhuIdeal hgr).sub_mem
    (by simpa only [zhuStar_of_mem_weight hgr hb',
          show ∀ p : ℕ, (p : ℤ) + (-1) = p - 1 by omega] using h1) h2

/-- **Centrality of the conformal vector modulo `O(V)`**: for any conformal vector $\omega$ and
grading-restricted decomposition for $L_0 = \omega_{(1)}$, $\omega * a - a * \omega \in O(V)$. -/
theorem zhuStar_conformal_comm_sub_mem_zhuIdeal {ω : V} {c : K} (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight) (a : V) :
    zhuStar hgr ω a - zhuStar hgr a ω ∈ zhuIdeal hgr := by
  have hcomm := zhuStar_comm_sub_mem_zhuIdeal hgr (mem_weight_two_of_isConformalVector hω hgr) a
  have hsum : (∑ᶠ i : ℕ, Ring.choose ((2 : ℤ) - 1) i • ((A.field ω)[[i]]) a) =
      A.translation a + A.virasoroMode ω 0 a := by
    rw [show (2 : ℤ) - 1 = ((1 : ℕ) : ℤ) by omega,
      finsum_eq_sum_range_of_vanish (K := 2) _ (fun i hi ↦ by
        rw [Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul]),
      sum_range_succ, sum_range_one]
    simp only [Ring.choose_zero_right, Ring.choose_one_right, one_smul, Nat.cast_zero, Nat.cast_one,
      hω.ncoeff_zero_eq_translation, virasoroMode_apply, zero_add]
  rw [hsum] at hcomm
  have hadd := (zhuIdeal hgr).add_mem hcomm (translation_add_L0_mem_zhuIdeal hgr a)
  rwa [sub_add_cancel] at hadd
end ZhuIdentities

/-! ### 2. The Zhu algebra `ZhuAlgebra` ($A(V) = V / O(V)$) -/
section ZhuAlgebraLinear
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  {A : FormalVertexAxioms K V} {L0 : V →ₗ[K] V} {weight : ℤ → Submodule K V}
/-- **Zhu's associative algebra** $A(V) = V / O(V)$ of a grading-restricted formal vertex algebra,
wrapped as a dedicated carrier so its `Ring` and `Algebra K` instances are non-orphan. -/
@[ext]
structure ZhuAlgebra (hgr : A.IsGradingRestricted L0 weight) where
  /-- The underlying quotient class in `V ⧸ zhuIdeal hgr`. -/
  val : V ⧸ zhuIdeal hgr

/-- Zero element of `ZhuAlgebra hgr`. -/
instance instZeroZhuAlgebra (hgr : A.IsGradingRestricted L0 weight) : Zero (ZhuAlgebra hgr) := ⟨⟨0⟩⟩

/-- Addition on `ZhuAlgebra hgr`. -/
instance instAddZhuAlgebra (hgr : A.IsGradingRestricted L0 weight) :
    Add (ZhuAlgebra hgr) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩

/-- Negation on `ZhuAlgebra hgr`. -/
instance instNegZhuAlgebra (hgr : A.IsGradingRestricted L0 weight) :
    Neg (ZhuAlgebra hgr) := ⟨fun x ↦ ⟨-x.val⟩⟩

/-- Subtraction on `ZhuAlgebra hgr`. -/
instance instSubZhuAlgebra (hgr : A.IsGradingRestricted L0 weight) :
    Sub (ZhuAlgebra hgr) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩

/-- Scalar multiplication by `K` on `ZhuAlgebra hgr`. -/
instance instSMulZhuAlgebra (hgr : A.IsGradingRestricted L0 weight) :
    SMul K (ZhuAlgebra hgr) := ⟨fun r x ↦ ⟨r • x.val⟩⟩

/-- Additive commutative group structure on `ZhuAlgebra hgr`. -/
instance instAddCommGroupZhuAlgebra (hgr : A.IsGradingRestricted L0 weight) :
    AddCommGroup (ZhuAlgebra hgr) where
  add_assoc x y z := ZhuAlgebra.ext (add_assoc x.val y.val z.val)
  zero_add x := ZhuAlgebra.ext (zero_add x.val); add_zero x := ZhuAlgebra.ext (add_zero x.val)
  nsmul n x := ⟨n • x.val⟩; nsmul_zero x := ZhuAlgebra.ext (zero_nsmul x.val)
  nsmul_succ n x := ZhuAlgebra.ext (succ_nsmul x.val n); zsmul n x := ⟨n • x.val⟩
  zsmul_zero' x := ZhuAlgebra.ext (zero_zsmul x.val)
  zsmul_succ' n x := ZhuAlgebra.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := ZhuAlgebra.ext (SubNegMonoid.zsmul_neg' n x.val)
  sub_eq_add_neg x y := ZhuAlgebra.ext (sub_eq_add_neg x.val y.val)
  neg_add_cancel x := ZhuAlgebra.ext (neg_add_cancel x.val)
  add_comm x y := ZhuAlgebra.ext (add_comm x.val y.val)

/-- `K`-module structure on `ZhuAlgebra hgr`. -/
instance instModuleZhuAlgebra (hgr : A.IsGradingRestricted L0 weight) :
    Module K (ZhuAlgebra hgr) where
  one_smul x := ZhuAlgebra.ext (one_smul K x.val)
  mul_smul r s x := ZhuAlgebra.ext (mul_smul r s x.val); smul_zero r := ZhuAlgebra.ext (smul_zero r)
  smul_add r x y := ZhuAlgebra.ext (smul_add r x.val y.val)
  add_smul r s x := ZhuAlgebra.ext (add_smul r s x.val)
  zero_smul x := ZhuAlgebra.ext (zero_smul K x.val)

/-- The canonical `K`-linear equivalence identifying `ZhuAlgebra hgr` with `V ⧸ zhuIdeal hgr`. -/
def zhuEquiv (hgr : A.IsGradingRestricted L0 weight) : ZhuAlgebra hgr ≃ₗ[K] V ⧸ zhuIdeal hgr where
  toFun := ZhuAlgebra.val; invFun := ZhuAlgebra.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp, grind =] theorem zhuEquiv_apply (hgr : A.IsGradingRestricted L0 weight)
    (x : ZhuAlgebra hgr) : zhuEquiv hgr x = x.val := by rfl

@[simp, grind =] theorem zhuEquiv_symm_apply (hgr : A.IsGradingRestricted L0 weight)
    (x : V ⧸ zhuIdeal hgr) : (zhuEquiv hgr).symm x = ⟨x⟩ := by rfl

/-- The canonical surjective `K`-linear quotient projection $V \to A(V)$. -/
def zhuMk (hgr : A.IsGradingRestricted L0 weight) : V →ₗ[K] ZhuAlgebra hgr :=
  (zhuEquiv hgr).symm.toLinearMap ∘ₗ (zhuIdeal hgr).mkQ

/-- Definitional unfolding of `VertexAlgebra.zhuMk`. -/
lemma zhuMk_def (hgr : A.IsGradingRestricted L0 weight) (a : V) :
    zhuMk hgr a = ⟨Submodule.Quotient.mk a⟩ := by rfl

@[simp, grind =] theorem val_zhuMk (hgr : A.IsGradingRestricted L0 weight) (a : V) :
    (zhuMk hgr a).val = Submodule.Quotient.mk a := by rfl

/-- The quotient projection `zhuMk hgr : V →ₗ[K] ZhuAlgebra hgr` is surjective. -/
theorem zhuMk_surjective (hgr : A.IsGradingRestricted L0 weight) :
    Function.Surjective (zhuMk hgr) :=
  (zhuEquiv hgr).symm.surjective.comp (Submodule.mkQ_surjective (zhuIdeal hgr))

@[simp] theorem ker_zhuMk (hgr : A.IsGradingRestricted L0 weight) :
    LinearMap.ker (zhuMk hgr) = zhuIdeal hgr := by
  ext a; rw [LinearMap.mem_ker, ZhuAlgebra.ext_iff, val_zhuMk]
  exact Submodule.Quotient.mk_eq_zero _

@[simp, grind =] theorem zhuMk_eq_zero_iff (hgr : A.IsGradingRestricted L0 weight) {a : V} :
    zhuMk hgr a = 0 ↔ a ∈ zhuIdeal hgr := by rw [← LinearMap.mem_ker, ker_zhuMk]

/-- `zhuMk hgr a = zhuMk hgr b` if and only if `a - b ∈ zhuIdeal hgr`. -/
theorem zhuMk_eq_iff (hgr : A.IsGradingRestricted L0 weight) {a b : V} :
    zhuMk hgr a = zhuMk hgr b ↔ a - b ∈ zhuIdeal hgr := by
  rw [← sub_eq_zero, ← map_sub, zhuMk_eq_zero_iff]

/-- Every element of `zhuIdeal hgr` maps to `0` under `zhuMk hgr`. -/
theorem zhuMk_eq_zero_of_mem (hgr : A.IsGradingRestricted L0 weight) {a : V}
    (ha : a ∈ zhuIdeal hgr) : zhuMk hgr a = 0 := (zhuMk_eq_zero_iff hgr).mpr ha

@[simp] theorem zhuMk_zhuCirc (hgr : A.IsGradingRestricted L0 weight) (a b : V) :
    zhuMk hgr (zhuCirc hgr a b) = 0 := zhuMk_eq_zero_of_mem hgr (zhuCirc_mem_zhuIdeal hgr a b)

@[simp] theorem zhuMk_translation_add_L0 (hgr : A.IsGradingRestricted L0 weight) (a : V) :
    zhuMk hgr (A.translation a + L0 a) = 0 :=
  zhuMk_eq_zero_of_mem hgr (translation_add_L0_mem_zhuIdeal hgr a)

/-- Multiplicative unit `1 = [|0⟩]` of `ZhuAlgebra hgr`. -/
instance instOneZhuAlgebra (hgr : A.IsGradingRestricted L0 weight) :
    One (ZhuAlgebra hgr) := ⟨zhuMk hgr A.vacuum⟩

@[simp, grind =] theorem zhuMk_vacuum (hgr : A.IsGradingRestricted L0 weight) :
    zhuMk hgr A.vacuum = 1 := by rfl
end ZhuAlgebraLinear
section ZhuAlgebraRing
variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  {A : FormalVertexAxioms K V} {L0 : V →ₗ[K] V} {weight : ℤ → Submodule K V}
private def zhuMulRight (hgr : A.IsGradingRestricted L0 weight) (a : V) :
    ZhuAlgebra hgr →ₗ[K] ZhuAlgebra hgr :=
  ((zhuIdeal hgr).liftQ (zhuMk hgr ∘ₗ zhuStar hgr a) fun _ hy ↦
    LinearMap.mem_ker.mpr (zhuMk_eq_zero_of_mem hgr (zhuStar_mem_zhuIdeal_right hgr a hy))) ∘ₗ
    (zhuEquiv hgr).toLinearMap

private lemma zhuMulRight_mk (hgr : A.IsGradingRestricted L0 weight) (a b : V) :
    zhuMulRight hgr a (zhuMk hgr b) = zhuMk hgr (zhuStar hgr a b) := by rfl

/-- The `K`-bilinear multiplication map on `ZhuAlgebra hgr` induced by `zhuStar hgr`. -/
def zhuMulLinear (hgr : A.IsGradingRestricted L0 weight) :
    ZhuAlgebra hgr →ₗ[K] ZhuAlgebra hgr →ₗ[K] ZhuAlgebra hgr :=
  ((zhuIdeal hgr).liftQ
    { toFun := zhuMulRight hgr
      map_add' := fun _ _ ↦ LinearMap.ext fun x ↦ by
        obtain ⟨b, rfl⟩ := zhuMk_surjective hgr x
        simp only [LinearMap.add_apply, zhuMulRight_mk, map_add]
      map_smul' := fun _ _ ↦ LinearMap.ext fun x ↦ by
        obtain ⟨b, rfl⟩ := zhuMk_surjective hgr x
        simp only [RingHom.id_apply, LinearMap.smul_apply, zhuMulRight_mk, map_smul] }
    fun _ hx ↦ by
      rw [LinearMap.mem_ker]; refine LinearMap.ext fun y ↦ ?_
      obtain ⟨b, rfl⟩ := zhuMk_surjective hgr y
      exact zhuMk_eq_zero_of_mem hgr (zhuStar_mem_zhuIdeal_left hgr hx b)) ∘ₗ
    (zhuEquiv hgr).toLinearMap

/-- Associative multiplication `[a] * [b] = [a * b]` on `ZhuAlgebra hgr`. -/
instance instMulZhuAlgebra (hgr : A.IsGradingRestricted L0 weight) :
    Mul (ZhuAlgebra hgr) := ⟨fun x y ↦ zhuMulLinear hgr x y⟩

@[simp, grind =] theorem zhuMk_zhuStar (hgr : A.IsGradingRestricted L0 weight) (a b : V) :
    zhuMk hgr (zhuStar hgr a b) = zhuMk hgr a * zhuMk hgr b := by rfl

/-- Associative unital ring structure on `ZhuAlgebra hgr`. -/
instance instRingZhuAlgebra (hgr : A.IsGradingRestricted L0 weight) : Ring (ZhuAlgebra hgr) :=
  { instAddCommGroupZhuAlgebra hgr with
    one := 1, mul := (· * ·)
    left_distrib := fun x y z ↦ map_add (zhuMulLinear hgr x) y z
    right_distrib := fun x y z ↦ by
      change zhuMulLinear hgr (x + y) z = zhuMulLinear hgr x z + zhuMulLinear hgr y z
      rw [map_add, LinearMap.add_apply]
    zero_mul := fun x ↦ by change zhuMulLinear hgr 0 x = 0; rw [map_zero, LinearMap.zero_apply]
    mul_zero := fun x ↦ map_zero (zhuMulLinear hgr x)
    mul_assoc := fun x y z ↦ by
      obtain ⟨a, rfl⟩ := zhuMk_surjective hgr x; obtain ⟨b, rfl⟩ := zhuMk_surjective hgr y
      obtain ⟨c, rfl⟩ := zhuMk_surjective hgr z
      rw [← zhuMk_zhuStar, ← zhuMk_zhuStar, ← zhuMk_zhuStar, ← zhuMk_zhuStar, zhuMk_eq_iff]
      exact zhuStar_assoc_sub_mem_zhuIdeal hgr a b c
    one_mul := fun x ↦ by
      obtain ⟨a, rfl⟩ := zhuMk_surjective hgr x
      rw [← zhuMk_vacuum, ← zhuMk_zhuStar, zhuStar_vacuum_left]
    mul_one := fun x ↦ by
      obtain ⟨a, rfl⟩ := zhuMk_surjective hgr x
      rw [← zhuMk_vacuum, ← zhuMk_zhuStar, zhuStar_vacuum_right] }

/-- Associative unital `K`-algebra structure on `ZhuAlgebra hgr`. -/
instance instAlgebraZhuAlgebra (hgr : A.IsGradingRestricted L0 weight) :
    Algebra K (ZhuAlgebra hgr) := Algebra.ofModule
    (fun r x y ↦ by
      change zhuMulLinear hgr (r • x) y = r • zhuMulLinear hgr x y
      rw [map_smul, LinearMap.smul_apply]) (fun r x y ↦ map_smul (zhuMulLinear hgr x) r y)

/-- Centrality of any conformal vector $\omega$ in `ZhuAlgebra hgr`: `[ω] * x = x * [ω]`. -/
theorem zhuMk_conformal_comm {ω : V} {c : K} (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight) (x : ZhuAlgebra hgr) :
    zhuMk hgr ω * x = x * zhuMk hgr ω := by
  obtain ⟨a, rfl⟩ := zhuMk_surjective hgr x; rw [← zhuMk_zhuStar, ← zhuMk_zhuStar, zhuMk_eq_iff]
  exact zhuStar_conformal_comm_sub_mem_zhuIdeal hω hgr a

/-- Commutator formula in `ZhuAlgebra hgr` for a homogeneous state $a \in V_{(k)}$. -/
theorem zhuMk_comm_of_mem_weight (hgr : A.IsGradingRestricted L0 weight) {k : ℤ} {a : V}
    (ha : a ∈ weight k) (b : V) :
    zhuMk hgr a * zhuMk hgr b - zhuMk hgr b * zhuMk hgr a =
      zhuMk hgr (∑ᶠ i : ℕ, Ring.choose (k - 1) i • ((A.field a)[[i]]) b) := by
  rw [← zhuMk_zhuStar, ← zhuMk_zhuStar, ← map_sub, zhuMk_eq_iff]
  exact zhuStar_comm_sub_mem_zhuIdeal hgr ha b

/-- Reduction of the `(-1)`-product in `ZhuAlgebra hgr` for $a \in V_{(k)}$ with $k \ge 1$. -/
theorem zhuMk_ncoeff_neg_one_of_mem_weight (hgr : A.IsGradingRestricted L0 weight) {k : ℕ}
    (hk : 1 ≤ k) {a : V} (ha : a ∈ weight (k : ℤ)) (b : V) :
    zhuMk hgr (((A.field a)[[-1]]) b) = zhuMk hgr b * zhuMk hgr a -
      ∑ i ∈ range (k - 1), (k - 1).choose (i + 1) • zhuMk hgr (((A.field a)[[i]]) b) := by
  have hlin : zhuMk hgr b * zhuMk hgr a -
      ∑ i ∈ range (k - 1), (k - 1).choose (i + 1) • zhuMk hgr (((A.field a)[[i]]) b) =
      zhuMk hgr (zhuStar hgr b a -
        ∑ i ∈ range (k - 1), (k - 1).choose (i + 1) • ((A.field a)[[i]]) b) := by
    rw [← zhuMk_zhuStar, map_sub, map_sum]
    exact congrArg _ (sum_congr rfl fun _ _ ↦ (map_nsmul _ _ _).symm)
  rw [hlin, zhuMk_eq_iff]; exact ncoeff_neg_one_sub_zhuStar_mem_zhuIdeal hgr hk ha b
end ZhuAlgebraRing

/-! ### 3. Singular subspace $\Omega(M)$ and `ZhuAlgebra`-module structure -/
section SingularSubspace
variable {R V M : Type*} [CommRing R] [AddCommGroup V] [Module R V]
  {A : FormalVertexAxioms R V} [AddCommGroup M] [Module R M]
/-- The **singular subspace**
$\Omega(M) = \{w \in M \mid \forall k \in \mathbb{Z},\, \forall v \in V_{(k)},\, \forall m \ge k,\,
v^M_{(m)} w = 0\}$ of a vertex module `W` with respect to a weight grading `weight`. -/
def singularSubmodule (W : FormalVertexModule A M) (weight : ℤ → Submodule R V) :
    Submodule R M where
  carrier := { w : M | ∀ (k : ℤ) ⦃v : V⦄, v ∈ weight k → ∀ m : ℤ, k ≤ m → ((W.field v)[[m]]) w = 0 }
  zero_mem' _ _ _ _ _ := map_zero _
  add_mem' {w₁ w₂} hw₁ hw₂ k v hv m hm := by rw [map_add, hw₁ k hv m hm, hw₂ k hv m hm, add_zero]
  smul_mem' r {w} hw k v hv m hm := by rw [map_smul, hw k hv m hm, smul_zero]

/-- Definitional carrier of `VertexAlgebra.singularSubmodule`. -/
lemma singularSubmodule_def (W : FormalVertexModule A M) (weight : ℤ → Submodule R V) :
    (singularSubmodule W weight : Set M) =
      { w : M | ∀ (k : ℤ) ⦃v : V⦄, v ∈ weight k → ∀ m : ℤ, k ≤ m → ((W.field v)[[m]]) w = 0 } :=
  by rfl

@[simp, grind =] theorem mem_singularSubmodule_iff {W : FormalVertexModule A M}
    {weight : ℤ → Submodule R V} {w : M} : w ∈ singularSubmodule W weight ↔
      ∀ (k : ℤ) ⦃v : V⦄, v ∈ weight k → ∀ m : ℤ, k ≤ m → ((W.field v)[[m]]) w = 0 := by rfl
end SingularSubspace
section ZeroModeRepresentation
variable {K V M : Type*} [Field K] [AddCommGroup V] [Module K V]
  {A : FormalVertexAxioms K V} {L0 : V →ₗ[K] V} {weight : ℤ → Submodule K V}
  [AddCommGroup M] [Module K M]
private def moduleModeAt (W : FormalVertexModule A M) (n : ℤ) : V →ₗ[K] Module.End K M where
  toFun v := (W.field v)[[n]]
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- The **zero-mode operator map** $o_M : V \to_K \mathrm{End}_K(M)$ on a vertex module `W`,
sending each homogeneous state $v \in V_{(k)}$ to its degree-preserving mode $v^M_{(k - 1)}$. -/
def moduleZeroMode (W : FormalVertexModule A M) (hgr : A.IsGradingRestricted L0 weight) :
    V →ₗ[K] Module.End K M := DirectSum.toModule K ℤ (Module.End K M)
    (fun k ↦ (moduleModeAt W (k - 1)).comp (weight k).subtype) ∘ₗ
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap weight) hgr.isInternal).symm.toLinearMap

/-- Evaluation of `moduleZeroMode W hgr` on a homogeneous state $v \in V_{(k)}$:
`moduleZeroMode W hgr v = (W.field v)[[k - 1]]`. -/
theorem moduleZeroMode_of_mem_weight (W : FormalVertexModule A M)
    (hgr : A.IsGradingRestricted L0 weight) {k : ℤ} {v : V} (hv : v ∈ weight k) :
    moduleZeroMode W hgr v = (W.field v)[[k - 1]] := by
  have hsymm : (LinearEquiv.ofBijective (DirectSum.coeLinearMap weight) hgr.isInternal).symm v =
      DirectSum.lof K ℤ (fun i ↦ weight i) k ⟨v, hv⟩ :=
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap weight) hgr.isInternal).injective <| by
      rw [LinearEquiv.apply_symm_apply]
      exact (DirectSum.coeLinearMap_lof (fun i ↦ weight i) k ⟨v, hv⟩).symm
  rw [moduleZeroMode, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hsymm,
      DirectSum.toModule_lof]; rfl

@[simp] theorem moduleZeroMode_vacuum (W : FormalVertexModule A M)
    (hgr : A.IsGradingRestricted L0 weight) : moduleZeroMode W hgr A.vacuum = 1 := by
  rw [moduleZeroMode_of_mem_weight W hgr hgr.vacuum_mem, zero_sub, W.ncoeff_neg_one_field_vacuum]

/-- On any conformal formal vertex algebra `(A, ω, c)`, the zero mode of `ω` is `(W.field ω)[[1]]`.
-/
theorem moduleZeroMode_conformal [CharZero K] (W : FormalVertexModule A M) {ω : V} {c : K}
    (hω : A.IsConformalVector ω c) (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight) :
    moduleZeroMode W hgr ω = (W.field ω)[[1]] := by
  rw [moduleZeroMode_of_mem_weight W hgr (mem_weight_two_of_isConformalVector hω hgr),
    show (2 : ℤ) - 1 = 1 by omega]

private lemma forall_mem_weight_linear {P : Type*} [AddCommGroup P] [Module K P]
    (h : DirectSum.IsInternal weight) (S : Submodule K P) (f : V →ₗ[K] P)
    (hf : ∀ k : ℤ, ∀ a ∈ weight k, f a ∈ S) (a : V) : f a ∈ S :=
  (show (⊤ : Submodule K V) ≤ S.comap f by
    rw [← h.submodule_iSup_eq_top]; exact iSup_le fun k x hx ↦ hf k x hx) Submodule.mem_top

/-- **Stability of the singular subspace**: for every state $a \in V$, the zero mode
`moduleZeroMode W hgr a` preserves `singularSubmodule W weight`. -/
theorem moduleZeroMode_mem_singularSubmodule (W : FormalVertexModule A M)
    (hgr : A.IsGradingRestricted L0 weight) (a : V) {w : M}
    (hw : w ∈ singularSubmodule W weight) :
    moduleZeroMode W hgr a w ∈ singularSubmodule W weight := by
  let f : V →ₗ[K] M :=
    { toFun := fun u ↦ moduleZeroMode W hgr u w,
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp }
  change f a ∈ singularSubmodule W weight
  refine forall_mem_weight_linear hgr.isInternal (singularSubmodule W weight) f
    (fun k a' ha' ↦ ?_) a
  rw [mem_singularSubmodule_iff]; intro l b hb m hm
  change ((W.field b)[[m]]) (moduleZeroMode W hgr a' w) = 0
  rw [moduleZeroMode_of_mem_weight W hgr ha']
  have hlie := W.lie_ncoeff_apply_eq_finsum b a' w m (k - 1)
  rw [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    hw l hb m hm, map_zero, sub_zero] at hlie
  rw [hlie]; exact finsum_eq_zero_of_forall_eq_zero fun r ↦ by
    rw [hw (l + k - r - 1) (hgr.ncoeff_mem r hb ha') (m + (k - 1) - r) (by omega), smul_zero]

private lemma moduleZeroMode_borcherds_eval (W : FormalVertexModule A M)
    (hgr : A.IsGradingRestricted L0 weight) {k l : ℤ} {a' b' : V} (ha' : a' ∈ weight k)
    (hb' : b' ∈ weight l) (q n : ℤ) (hqn : q + n = -2) (w : M) :
    moduleZeroMode W hgr (∑ᶠ i : ℕ, Ring.choose k i • ((A.field a')[[q + i]]) b') w =
      ∑ᶠ i : ℕ, Ring.choose k i • ((W.field (((A.field a')[[q + i]]) b'))[[k + l + n - i]]) w := by
  obtain ⟨N, hN⟩ := (A.field a').exists_forall_ncoeff_apply_eq_zero b'; let I := N + q.natAbs
  have hvan1 : ∀ i : ℕ, I ≤ i → Ring.choose k i • ((A.field a')[[q + i]]) b' = 0 := fun i hi ↦ by
    rw [hN _ (by omega), smul_zero]
  have hvan2 : ∀ i : ℕ, I ≤ i → Ring.choose k i •
      ((W.field (((A.field a')[[q + i]]) b'))[[k + l + n - i]]) w = 0 := fun i hi ↦ by
    rw [hN _ (by omega), map_zero, map_zero, Pi.zero_apply, LinearMap.zero_apply, smul_zero]
  rw [finsum_eq_sum_range_of_vanish _ hvan1, map_sum, LinearMap.sum_apply,
    finsum_eq_sum_range_of_vanish _ hvan2]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, LinearMap.smul_apply, moduleZeroMode_of_mem_weight W hgr
    (hgr.ncoeff_mem (q + i) ha' hb'), show k + l - (q + (i : ℤ)) - 1 - 1 = k + l + n - i by omega]

/-- **Vanishing of `O(V)` on the singular subspace**: every $x \in O(V)$ acts as zero on
`singularSubmodule W weight` via `moduleZeroMode W hgr`. -/
theorem moduleZeroMode_eq_zero_of_mem_zhuIdeal (W : FormalVertexModule A M)
    (hgr : A.IsGradingRestricted L0 weight) {x : V} (hx : x ∈ zhuIdeal hgr) {w : M}
    (hw : w ∈ singularSubmodule W weight) : moduleZeroMode W hgr x w = 0 := by
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ h ↦ by simp [h]) hx
  rintro _ ⟨a, b, rfl⟩; let B : V →ₗ[K] V →ₗ[K] M :=
    { toFun := fun u ↦
        { toFun := fun v ↦ moduleZeroMode W hgr (zhuCirc hgr u v) w,
          map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by simp },
      map_add' := fun _ _ ↦ by ext _; simp, map_smul' := fun _ _ ↦ by ext _; simp }
  change B a b ∈ (⊥ : Submodule K M)
  refine forall_mem_weight_linear hgr.isInternal ⊥ (B.flip b) (fun k a' ha' ↦ ?_) a
  refine forall_mem_weight_linear hgr.isInternal ⊥ (B a') (fun l b' hb' ↦ ?_) b
  rw [Submodule.mem_bot]; change moduleZeroMode W hgr (zhuCirc hgr a' b') w = 0
  rw [zhuCirc_of_mem_weight hgr ha',
    show (∑ᶠ j : ℕ, Ring.choose k j • ((A.field a')[[j - 2]]) b') =
      ∑ᶠ i : ℕ, Ring.choose k i • ((A.field a')[[-2 + i]]) b' from
      finsum_congr fun i ↦ by rw [show (i : ℤ) - 2 = -2 + i by omega],
    moduleZeroMode_borcherds_eval W hgr ha' hb' (-2) 0 (by omega) w]
  have hborch := W.borcherds_identity a' b' w k l (-2)
  have h1 : (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose (-2 : ℤ) i •
      ((W.field a')[[k + (-2) - i]]) (((W.field b')[[l + i]]) w)) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun i ↦ by
      rw [hw l hb' (l + i) (by omega), map_zero, smul_zero, smul_zero]
  have h2 : (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose (-2 : ℤ) i • ((-2 : ℤ).negOnePow : ℤ) •
      ((W.field b')[[l + (-2) - i]]) (((W.field a')[[k + i]]) w)) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun i ↦ by
      rw [hw k ha' (k + i) (by omega), map_zero, smul_zero, smul_zero, smul_zero]
  rw [h1, h2, sub_zero] at hborch; simpa only [add_zero] using hborch

/-- **Multiplicativity of zero modes on the singular subspace**: for all $a, b \in V$ and
$w \in \Omega(M)$, `o(a * b) w = o(a) (o(b) w)`. -/
theorem moduleZeroMode_zhuStar (W : FormalVertexModule A M)
    (hgr : A.IsGradingRestricted L0 weight) (a b : V) {w : M}
    (hw : w ∈ singularSubmodule W weight) :
    moduleZeroMode W hgr (zhuStar hgr a b) w =
      moduleZeroMode W hgr a (moduleZeroMode W hgr b w) := by
  let B : V →ₗ[K] V →ₗ[K] M :=
    { toFun := fun u ↦
        { toFun := fun v ↦
            moduleZeroMode W hgr (zhuStar hgr u v) w -
              moduleZeroMode W hgr u (moduleZeroMode W hgr v w),
          map_add' := fun _ _ ↦ by simp; abel, map_smul' := fun _ _ ↦ by simp [smul_sub] },
      map_add' := fun _ _ ↦ by ext _; simp; abel, map_smul' := fun _ _ ↦ by ext _; simp [smul_sub] }
  suffices h : B a b ∈ (⊥ : Submodule K M) by rw [Submodule.mem_bot] at h; exact sub_eq_zero.mp h
  refine forall_mem_weight_linear hgr.isInternal ⊥ (B.flip b) (fun k a' ha' ↦ ?_) a
  refine forall_mem_weight_linear hgr.isInternal ⊥ (B a') (fun l b' hb' ↦ ?_) b
  rw [Submodule.mem_bot]; change moduleZeroMode W hgr (zhuStar hgr a' b') w -
    moduleZeroMode W hgr a' (moduleZeroMode W hgr b' w) = 0
  rw [sub_eq_zero, zhuStar_of_mem_weight hgr ha',
    show (∑ᶠ j : ℕ, Ring.choose k j • ((A.field a')[[j - 1]]) b') =
      ∑ᶠ i : ℕ, Ring.choose k i • ((A.field a')[[-1 + i]]) b' from
      finsum_congr fun i ↦ by rw [show (i : ℤ) - 1 = -1 + i by omega],
    moduleZeroMode_borcherds_eval W hgr ha' hb' (-1) (-1) (by omega) w]
  have hborch := W.borcherds_identity a' b' w k (l - 1) (-1)
  have h1 : (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose (-1 : ℤ) i •
      ((W.field a')[[k + (-1) - i]]) (((W.field b')[[l - 1 + i]]) w)) =
      moduleZeroMode W hgr a' (moduleZeroMode W hgr b' w) := by
    rw [finsum_eq_single _ 0 (fun i hi ↦ by
      rw [hw l hb' (l - 1 + i) (by omega), map_zero, smul_zero, smul_zero])]
    simp only [pow_zero, Ring.choose_zero_right, one_smul, Nat.cast_zero, sub_zero, add_zero,
      moduleZeroMode_of_mem_weight W hgr ha', moduleZeroMode_of_mem_weight W hgr hb',
      show k + (-1 : ℤ) = k - 1 by omega]
  have h2 : (∑ᶠ i : ℕ, (-1 : ℤ) ^ i • Ring.choose (-1 : ℤ) i • ((-1 : ℤ).negOnePow : ℤ) •
      ((W.field b')[[l - 1 + (-1) - i]]) (((W.field a')[[k + i]]) w)) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun i ↦ by
      rw [hw k ha' (k + i) (by omega), map_zero, smul_zero, smul_zero, smul_zero]
  rw [h1, h2, sub_zero] at hborch; rw [← hborch]
  exact finsum_congr fun i ↦ by rw [show k + l + (-1) - (i : ℤ) = k + (l - 1) - i by omega]

/-- The `K`-algebra representation `ZhuAlgebra hgr →ₐ[K] Module.End K (singularSubmodule W weight)`
sending `[v]` to the restriction of `moduleZeroMode W hgr v` to `singularSubmodule W weight`. -/
def zhuActionHom [CharZero K] (W : FormalVertexModule A M)
    (hgr : A.IsGradingRestricted L0 weight) :
    ZhuAlgebra hgr →ₐ[K] Module.End K (singularSubmodule W weight) :=
  let toLin : ZhuAlgebra hgr →ₗ[K] Module.End K (singularSubmodule W weight) :=
    ((zhuIdeal hgr).liftQ
      { toFun := fun v ↦
          (moduleZeroMode W hgr v).restrict fun _ hw ↦
            moduleZeroMode_mem_singularSubmodule W hgr v hw,
        map_add' := fun _ _ ↦ by ext ⟨_, _⟩; simp, map_smul' := fun _ _ ↦ by ext ⟨_, _⟩; simp }
      fun _ hx ↦ by
        rw [LinearMap.mem_ker]; ext ⟨w, hw⟩
        exact moduleZeroMode_eq_zero_of_mem_zhuIdeal W hgr hx hw) ∘ₗ (zhuEquiv hgr).toLinearMap
  { toFun := toLin, map_zero' := map_zero toLin, map_add' := map_add toLin
    map_one' := by
      ext ⟨w, hw⟩; change moduleZeroMode W hgr A.vacuum w = w
      rw [moduleZeroMode_vacuum W, one_apply_eq_self]
    map_mul' := fun x y ↦ by
      obtain ⟨a, rfl⟩ := zhuMk_surjective hgr x; obtain ⟨b, rfl⟩ := zhuMk_surjective hgr y
      ext ⟨w, hw⟩; change moduleZeroMode W hgr (zhuStar hgr a b) w =
        moduleZeroMode W hgr a (moduleZeroMode W hgr b w)
      exact moduleZeroMode_zhuStar W hgr a b hw
    commutes' := fun r ↦ by
      ext ⟨w, hw⟩; change moduleZeroMode W hgr (r • A.vacuum) w = r • w
      rw [map_smul, LinearMap.smul_apply, moduleZeroMode_vacuum W, one_apply_eq_self] }

@[simp, grind =] theorem zhuActionHom_zhuMk_apply [CharZero K] (W : FormalVertexModule A M)
    (hgr : A.IsGradingRestricted L0 weight) (v : V) (w : singularSubmodule W weight) :
    ((zhuActionHom W hgr (zhuMk hgr v) w : singularSubmodule W weight) : M) =
      moduleZeroMode W hgr v w := by rfl

/-- Canonical `ZhuAlgebra hgr`-module structure on `singularSubmodule W weight`. -/
instance instModuleZhuAlgebraSingularSubmodule [CharZero K] (W : FormalVertexModule A M)
    (hgr : A.IsGradingRestricted L0 weight) :
    Module (ZhuAlgebra hgr) (singularSubmodule W weight) :=
  Module.compHom (singularSubmodule W weight) (zhuActionHom W hgr).toRingHom

/-- Scalar tower compatibility between `K`, `ZhuAlgebra hgr`, and `singularSubmodule W weight`. -/
instance instIsScalarTowerZhuAlgebraSingularSubmodule [CharZero K] (W : FormalVertexModule A M)
    (hgr : A.IsGradingRestricted L0 weight) :
    IsScalarTower K (ZhuAlgebra hgr) (singularSubmodule W weight) where
  smul_assoc r x w := by
    change zhuActionHom W hgr (r • x) w = r • zhuActionHom W hgr x w
    rw [map_smul, LinearMap.smul_apply]

@[simp, grind =] theorem zhuMk_smul_singularSubmodule [CharZero K] (W : FormalVertexModule A M)
    (hgr : A.IsGradingRestricted L0 weight) (v : V) (w : singularSubmodule W weight) :
    ((zhuMk hgr v • w : singularSubmodule W weight) : M) = moduleZeroMode W hgr v w := by rfl

/-- Action of a conformal vector class `[ω]` on `singularSubmodule W weight` is `L_0^M = ω^M_{(1)}`.
-/
theorem zhuMk_conformal_smul_singularSubmodule [CharZero K] (W : FormalVertexModule A M)
    {ω : V} {c : K} (hω : A.IsConformalVector ω c)
    (hgr : A.IsGradingRestricted (A.virasoroMode ω 0) weight) (w : singularSubmodule W weight) :
    ((zhuMk hgr ω • w : singularSubmodule W weight) : M) = ((W.field ω)[[1]]) w := by
  rw [zhuMk_smul_singularSubmodule W hgr, moduleZeroMode_conformal W hω hgr]
end ZeroModeRepresentation

/-! ### 4. Non-vacuity and separation witnesses -/
section Witnesses
open TauCeti.FormalVertexAxioms
private lemma ncoeff_zero_derivation_of_ne_neg_one {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Algebra ℚ A] (a : A) {k : ℤ} (hk : k ≠ -1) :
    (((0 : Derivation R A A).formalVertexAxioms.field a)[[k]]) = 0 := by
  rcases le_or_gt 0 k with hnonneg | hneg
  · exact Derivation.ncoeff_formalVertexAxioms_field_of_nonneg (0 : Derivation R A A) a hnonneg
  · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = -(j + 1 : ℕ) - 1 := ⟨(-k - 2).toNat, by omega⟩
    rw [Derivation.ncoeff_formalVertexAxioms_field_neg (0 : Derivation R A A) a (j + 1)]
    simp [pow_succ]

/-- **Positive witness 1**: on $(\mathbb{C}, 0)$, `zhuIdeal` vanishes identically (`= ⊥`). -/
theorem zhuIdeal_zero_derivation_complex :
    zhuIdeal isGradingRestricted_zero_derivation_complex.1 = ⊥ := by
  rw [zhuIdeal_def, eq_bot_iff, Submodule.span_le]
  rintro _ ⟨a, b, rfl⟩; rw [SetLike.mem_coe, Submodule.mem_bot]
  have ha : a ∈ (if (0 : ℤ) = 0 then (⊤ : Submodule ℂ ℂ) else ⊥) := by simp
  rw [zhuCirc_of_mem_weight isGradingRestricted_zero_derivation_complex.1 ha b]
  refine finsum_eq_zero_of_forall_eq_zero fun j ↦ ?_; cases j with
  | zero =>
    rw [Nat.cast_zero, zero_sub, ncoeff_zero_derivation_of_ne_neg_one a (by omega),
      LinearMap.zero_apply, smul_zero]
  | succ j =>
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, Ring.choose_natCast, Nat.choose_zero_succ,
      Nat.cast_zero, zero_smul]

/-- Explicit $\mathbb{C}$-algebra isomorphism `ZhuAlgebra (ℂ, 0) ≃ₐ[ℂ] ℂ`. -/
def zhuAlgebraZeroDerivationComplexEquiv :
    ZhuAlgebra isGradingRestricted_zero_derivation_complex.1 ≃ₐ[ℂ] ℂ :=
  let hgr := isGradingRestricted_zero_derivation_complex.1; let toLin : ZhuAlgebra hgr →ₗ[ℂ] ℂ :=
    ((zhuIdeal hgr).liftQ (LinearMap.id : ℂ →ₗ[ℂ] ℂ)
      (by rw [zhuIdeal_zero_derivation_complex]; exact bot_le)) ∘ₗ (zhuEquiv hgr).toLinearMap
  have hmk : ∀ z : ℂ, toLin (zhuMk hgr z) = z := fun _ ↦ rfl
  have hstar : ∀ a b : ℂ, zhuStar hgr a b = a * b := fun a b ↦ by
    have ha : a ∈ (if (0 : ℤ) = 0 then (⊤ : Submodule ℂ ℂ) else ⊥) := by simp
    rw [zhuStar_of_mem_weight hgr ha b, finsum_eq_single _ 0 (fun j hj ↦ by
        obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
        rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, Ring.choose_natCast, Nat.choose_zero_succ,
          Nat.cast_zero, zero_smul])]; simp
  AlgEquiv.ofAlgHom
    { toFun := toLin, map_zero' := map_zero toLin, map_add' := map_add toLin
      map_one' := by rw [← zhuMk_vacuum hgr, hmk, Derivation.formalVertexAxioms_vacuum]
      map_mul' := fun x y ↦ by
        obtain ⟨a, rfl⟩ := zhuMk_surjective hgr x; obtain ⟨b, rfl⟩ := zhuMk_surjective hgr y
        rw [← zhuMk_zhuStar, hmk, hmk, hmk]; exact hstar a b
      commutes' := fun r ↦ by
        rw [Algebra.algebraMap_eq_smul_one, map_smul, ← zhuMk_vacuum hgr, hmk]; simp }
    (Algebra.ofId ℂ (ZhuAlgebra hgr)) (AlgHom.ext fun r ↦ by
      change toLin (algebraMap ℂ (ZhuAlgebra hgr) r) = r
      rw [Algebra.algebraMap_eq_smul_one, map_smul, ← zhuMk_vacuum hgr, hmk]; simp)
    (AlgHom.ext fun x ↦ by
      obtain ⟨a, rfl⟩ := zhuMk_surjective hgr x
      change algebraMap ℂ (ZhuAlgebra hgr) (toLin (zhuMk hgr a)) = zhuMk hgr a
      rw [hmk, Algebra.algebraMap_eq_smul_one, ← zhuMk_vacuum, ← map_smul]; simp)

@[simp, grind =] theorem zhuAlgebraZeroDerivationComplexEquiv_zhuMk (z : ℂ) :
    zhuAlgebraZeroDerivationComplexEquiv
      (zhuMk isGradingRestricted_zero_derivation_complex.1 z) = z := by rfl

@[simp, grind =] theorem zhuAlgebraZeroDerivationComplexEquiv_symm_apply (z : ℂ) :
    zhuAlgebraZeroDerivationComplexEquiv.symm z =
      zhuMk isGradingRestricted_zero_derivation_complex.1 z := by
  apply zhuAlgebraZeroDerivationComplexEquiv.injective
  rw [AlgEquiv.apply_symm_apply, zhuAlgebraZeroDerivationComplexEquiv_zhuMk]

/-- Active module-action witness on the adjoint module of $(\mathbb{C}, 0)$: `1` lies in the
singular subspace and `[z] • 1 = z`. -/
theorem singularSubmodule_zero_derivation_complex_witness (z : ℂ) :
    let hgr := isGradingRestricted_zero_derivation_complex.1
    let W := PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule
      (0 : Derivation ℂ ℂ ℂ).formalVertexAxioms
    ∃ h1 : (1 : ℂ) ∈ singularSubmodule W (fun n : ℤ ↦ if n = 0 then ⊤ else ⊥),
      ((zhuMk hgr z • (⟨1, h1⟩ : singularSubmodule W _) : singularSubmodule W _) : ℂ) = z := by
  intro hgr W; have h1 : (1 : ℂ) ∈ singularSubmodule W (fun n : ℤ ↦ if n = 0 then ⊤ else ⊥) := by
    intro k v hv m hm; rcases eq_or_ne k 0 with rfl | hk
    · rw [PaperLib.Algebra.Vertex.FormalVertexAxioms.selfModule_field,
        Derivation.ncoeff_formalVertexAxioms_field_of_nonneg _ v hm, LinearMap.zero_apply]
    · simp only [hk, ↓reduceIte, Submodule.mem_bot] at hv; simp [hv]
  refine ⟨h1, ?_⟩; have hz : z ∈ (if (0 : ℤ) = 0 then (⊤ : Submodule ℂ ℂ) else ⊥) := by simp
  rw [zhuMk_smul_singularSubmodule W hgr, moduleZeroMode_of_mem_weight W hgr hz]; simp [W]

/-- **Separation witness**: on $(\mathbb{C}[X], 0)$ with the Euler grading,
`Polynomial.X ∈ zhuIdeal`. -/
theorem X_mem_zhuIdeal_euler_polynomial_complex :
    Polynomial.X ∈ zhuIdeal isGradingRestricted_euler_polynomial_complex.1 := by
  have h := translation_add_L0_mem_zhuIdeal isGradingRestricted_euler_polynomial_complex.1
    (Polynomial.X : Polynomial ℂ)
  have hL0 : eulerOperatorComplex Polynomial.X = Polynomial.X := by
    simpa using eulerOperatorComplex_X_pow 1
  have hT : (0 : Derivation ℂ (Polynomial ℂ) (Polynomial ℂ)).formalVertexAxioms.translation
      Polynomial.X = 0 := by rw [Derivation.formalVertexAxioms_translation]; rfl
  rwa [hT, hL0, zero_add] at h

@[simp] theorem zhuMk_X_euler_polynomial_complex :
    zhuMk isGradingRestricted_euler_polynomial_complex.1 Polynomial.X = 0 :=
  (zhuMk_eq_zero_iff _).mpr X_mem_zhuIdeal_euler_polynomial_complex

/-- On $(\mathbb{C}[X], 0)$ with the Euler grading, `zhuIdeal` is nonzero (`≠ ⊥`). -/
theorem zhuIdeal_ne_bot_euler_polynomial_complex :
    zhuIdeal isGradingRestricted_euler_polynomial_complex.1 ≠ ⊥ := by
  intro hbot; have hX := X_mem_zhuIdeal_euler_polynomial_complex
  rw [hbot, Submodule.mem_bot] at hX; exact Polynomial.X_ne_zero hX

/-- On $(\mathbb{C}[X], 0)$ with the Euler grading, `zhuMk _ 1 = 1` and `1 ≠ 0` in the Zhu algebra.
-/
theorem zhuMk_one_euler_polynomial_complex :
    zhuMk isGradingRestricted_euler_polynomial_complex.1 (1 : Polynomial ℂ) = 1 ∧
      zhuMk isGradingRestricted_euler_polynomial_complex.1 (1 : Polynomial ℂ) ≠ 0 := by
  let hgr := isGradingRestricted_euler_polynomial_complex.1
  refine ⟨by simpa [Derivation.formalVertexAxioms_vacuum] using zhuMk_vacuum hgr, ?_⟩
  rw [ne_eq, zhuMk_eq_zero_iff]
  have hle : zhuIdeal hgr ≤ LinearMap.ker (Polynomial.lcoeff ℂ 0) := by
    rw [zhuIdeal_def, Submodule.span_le]; rintro _ ⟨a, b, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have hmem : zhuCirc hgr a b ∈ LinearMap.ker (Polynomial.lcoeff ℂ 0) := by
      refine forall_mem_of_linear_weight hgr.isInternal (LinearMap.ker (Polynomial.lcoeff ℂ 0))
        ((zhuCirc hgr).flip b) (fun k u hu ↦ ?_) a
      rw [LinearMap.mem_ker, LinearMap.flip_apply, zhuCirc_of_mem_weight hgr hu b,
        finsum_eq_single _ 1 (fun j hj ↦ by
          rw [ncoeff_zero_derivation_of_ne_neg_one u (by omega), LinearMap.zero_apply, smul_zero])]
      simp only [Nat.cast_one, show (1 : ℤ) - 2 = -1 by omega, Ring.choose_one_right,
        Derivation.ncoeff_neg_one_formalVertexAxioms_field_apply, map_zsmul]
      rcases lt_or_ge k 0 with hk | hk
      · rw [eulerWeightComplex_of_neg hk, Submodule.mem_bot] at hu; simp [hu]
      · obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le hk
        rcases eq_or_ne r 0 with rfl | hr
        · simp
        · rw [eulerWeightComplex_natCast, Submodule.mem_span_singleton] at hu
          obtain ⟨c, rfl⟩ := hu
          rw [Polynomial.lcoeff_apply, smul_mul_assoc, AddMonoidAlgebra.coeff_smul_apply,
            Polynomial.coeff_X_pow_mul', ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)),
            smul_zero, smul_zero]
    exact LinearMap.mem_ker.mp hmem
  intro h1; have hc := LinearMap.mem_ker.mp (hle h1); simp [Polynomial.lcoeff_apply] at hc

/-- Concrete `[Nontrivial]` separation witness: the Zhu algebra of $(\mathbb{C}[X], 0)$ with the
Euler grading is nontrivial despite having nontrivial ideal `zhuIdeal ≠ ⊥`. -/
theorem nontrivial_zhuAlgebra_euler_polynomial_complex :
    Nontrivial (ZhuAlgebra isGradingRestricted_euler_polynomial_complex.1) :=
  ⟨⟨1, 0, by
    rw [← zhuMk_one_euler_polynomial_complex.1]; exact zhuMk_one_euler_polynomial_complex.2⟩⟩
end Witnesses
end VertexAlgebra
namespace TauCeti.FormalVertexAxioms
-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
export VertexAlgebra (zhuCirc zhuCirc_of_mem_weight zhuStar zhuStar_of_mem_weight zhuIdeal
  zhuIdeal_def zhuCirc_mem_zhuIdeal zhuCirc_vacuum_right translation_add_L0_mem_zhuIdeal
  zhuStar_vacuum_left zhuStar_vacuum_right zhuStar_vacuum_right_sub_mem_zhuIdeal
  ZhuAlgebra instZeroZhuAlgebra instAddZhuAlgebra instNegZhuAlgebra instSubZhuAlgebra
  instSMulZhuAlgebra instAddCommGroupZhuAlgebra instModuleZhuAlgebra zhuEquiv zhuEquiv_apply
  zhuEquiv_symm_apply zhuMk zhuMk_def val_zhuMk zhuMk_surjective ker_zhuMk zhuMk_eq_zero_iff
  zhuMk_eq_iff zhuMk_eq_zero_of_mem zhuMk_zhuCirc zhuMk_translation_add_L0 instOneZhuAlgebra
  zhuMk_vacuum zhuCirc_shift_mem_zhuIdeal zhuStar_sub_symm_mem_zhuIdeal
  zhuStar_comm_sub_mem_zhuIdeal ncoeff_neg_one_sub_zhuStar_mem_zhuIdeal zhuStar_mem_zhuIdeal_left
  zhuStar_mem_zhuIdeal_right zhuStar_assoc_sub_mem_zhuIdeal
  zhuStar_conformal_comm_sub_mem_zhuIdeal zhuMulLinear instMulZhuAlgebra zhuMk_zhuStar
  instRingZhuAlgebra instAlgebraZhuAlgebra zhuMk_conformal_comm zhuMk_comm_of_mem_weight
  zhuMk_ncoeff_neg_one_of_mem_weight zhuIdeal_zero_derivation_complex
  zhuAlgebraZeroDerivationComplexEquiv zhuAlgebraZeroDerivationComplexEquiv_zhuMk
  zhuAlgebraZeroDerivationComplexEquiv_symm_apply singularSubmodule_zero_derivation_complex_witness
  X_mem_zhuIdeal_euler_polynomial_complex zhuMk_X_euler_polynomial_complex
  zhuIdeal_ne_bot_euler_polynomial_complex zhuMk_one_euler_polynomial_complex
  nontrivial_zhuAlgebra_euler_polynomial_complex)
namespace ZhuAlgebra
export VertexAlgebra.ZhuAlgebra (mk val ext ext_iff)
end ZhuAlgebra
alias IsConformalVector.mem_weight_two := VertexAlgebra.mem_weight_two_of_isConformalVector
end TauCeti.FormalVertexAxioms

namespace TauCeti.FormalVertexModule
-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
export VertexAlgebra (singularSubmodule singularSubmodule_def mem_singularSubmodule_iff
  moduleZeroMode moduleZeroMode_of_mem_weight moduleZeroMode_vacuum moduleZeroMode_conformal
  moduleZeroMode_mem_singularSubmodule moduleZeroMode_eq_zero_of_mem_zhuIdeal
  moduleZeroMode_zhuStar zhuActionHom zhuActionHom_zhuMk_apply
  instModuleZhuAlgebraSingularSubmodule instIsScalarTowerZhuAlgebraSingularSubmodule
  zhuMk_smul_singularSubmodule zhuMk_conformal_smul_singularSubmodule)
end TauCeti.FormalVertexModule
