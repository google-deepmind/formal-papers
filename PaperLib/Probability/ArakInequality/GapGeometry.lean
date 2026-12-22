module

public import PaperLib.Combinatorics.Additive.GeneralizedProgression.Basic
public import PaperLib.Combinatorics.Additive.GeneralizedProgression.ProperEmbedding
public import PaperLib.Probability.ArakInequality.Progressions
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Real

import PaperLib.Combinatorics.Additive.GeneralizedProgression.Freiman
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Long-Range Generalized Arithmetic Progression Geometry

Reusable, paper-independent Euclidean and torsion-free generalized arithmetic progression (GAP)
geometry machinery, proved strictly under standard Lean axioms.

## Main declarations

* `Finset.iterSum`: iterated Minkowski sum $kA$ of a finite subset of an additive commutative group.
* `AddCommGroup.CenteredProgression.kProperCompressionBound`,
  `AddCommGroup.CenteredProgression.exists_isKProper_subset_le_dim`:
  $s$-proper compression of centered progressions in torsion-free abelian groups.
* `AddCommGroup.CenteredProgression.shrinkDiv`,
  `AddCommGroup.CenteredProgression.mem_shrinkDiv_toFinset_of_isKProper_two`:
  coordinatewise shrinking of a $2$-proper centered progression from $D$-fold multiples.
* `AddCommGroup.CenteredProgression.toSymmGAP`:
  conversion from `AddCommGroup.CenteredProgression` to `ProbabilityTheory.SymmGAP`
  preserving image, properness, and cardinality.
* `ProbabilityTheory.volume_iterSum_add_ball_ge`:
  directional volume growth of iterated Minkowski sums thickened by balls in $\mathbb{R}^d$.
* `ProbabilityTheory.volume_gap_le_of_subset_homogeneity`:
  volume transfer from a subset $Y \subseteq Q$ to a thickened centered progression $Q$
  under a $3$-dilation cardinality bound.
* `ProbabilityTheory.exists_coarsened_proper_gap`:
  grid coarsening of a bounded-rank centered progression in $\mathbb{R}^d$ to a proper
  centered progression of controlled cardinality.
* `ProbabilityTheory.exists_long_range_proper_gap`:
  continuous long-range inverse Freiman theorem in $\mathbb{R}^d$.

## References

* Friedrich Götze, Andrei Yu. Zaitsev, *Improved applications of Arak's inequalities to the
  Littlewood--Offord problem*, arXiv:2304.02268 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Function MeasureTheory Real Set
open scoped BigOperators ENNReal Finset NNReal Pointwise RealInnerProductSpace Topology

/-! ### 1. Iterated Minkowski Sums on `Finset` -/

namespace Finset

section IterSum

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The $k$-fold iterated Minkowski sum $kA$ of a finite subset $A$ of an additive commutative
group, defined recursively by `iterSum 0 A = {0}` and `iterSum (k + 1) A = iterSum k A + A`. -/
def iterSum : ℕ → Finset G → Finset G
  | 0, _ => {0}
  | k + 1, A => iterSum k A + A

@[simp]
theorem iterSum_zero (A : Finset G) : iterSum 0 A = {0} := by rfl

theorem iterSum_succ (k : ℕ) (A : Finset G) : iterSum (k + 1) A = iterSum k A + A := by rfl

@[simp]
theorem iterSum_one (A : Finset G) : iterSum 1 A = A := by
  rw [iterSum_succ, iterSum_zero]
  ext x
  simp [Finset.mem_add]

/-- Additivity of iterated Minkowski sums: $(m + n)A = mA + nA$. -/
theorem iterSum_add (m n : ℕ) (A : Finset G) :
    iterSum (m + n) A = iterSum m A + iterSum n A := by
  induction n with
  | zero =>
    rw [Nat.add_zero, iterSum_zero]
    ext x
    simp [Finset.mem_add]
  | succ n ih =>
    rw [← Nat.add_assoc, iterSum_succ, ih, iterSum_succ, add_assoc]

/-- If $0 \in A$, then $0 \in kA$ for every $k \in \mathbb{N}$. -/
theorem zero_mem_iterSum {A : Finset G} (h0 : (0 : G) ∈ A) :
    ∀ k : ℕ, (0 : G) ∈ iterSum k A
  | 0 => by simp
  | k + 1 => Finset.mem_add.mpr ⟨0, zero_mem_iterSum h0 k, 0, h0, add_zero 0⟩

/-- If $0 \in A$ and $k_1 \le k_2$, then $k_1 A \subseteq k_2 A$. -/
theorem iterSum_mono_of_zero_mem {A : Finset G} (h0 : (0 : G) ∈ A) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) : iterSum k₁ A ⊆ iterSum k₂ A := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [iterSum_add]
  intro x hx
  exact Finset.mem_add.mpr ⟨x, hx, 0, zero_mem_iterSum h0 m, add_zero x⟩

/-- If $a \in A$, then $k \cdot a \in kA$ for every $k \in \mathbb{N}$. -/
theorem nsmul_mem_iterSum {A : Finset G} {a : G} (ha : a ∈ A) :
    ∀ k : ℕ, k • a ∈ iterSum k A
  | 0 => by simp
  | k + 1 => by
    rw [iterSum_succ, succ_nsmul]
    exact Finset.mem_add.mpr ⟨k • a, nsmul_mem_iterSum ha k, a, ha, rfl⟩

/-- Symmetry of $A$ is preserved by every iterated Minkowski sum $kA$. -/
theorem neg_mem_iterSum_of_symm {A : Finset G} (hsymm : ∀ a ∈ A, -a ∈ A) :
    ∀ {k : ℕ} {x : G}, x ∈ iterSum k A → -x ∈ iterSum k A
  | 0, x, hx => by simp only [iterSum_zero, Finset.mem_singleton] at hx ⊢; simp [hx]
  | k + 1, x, hx => by
    rw [iterSum_succ, Finset.mem_add] at hx ⊢
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    exact ⟨-u, neg_mem_iterSum_of_symm hsymm hu, -v, hsymm v hv, (neg_add u v).symm⟩

/-- If $0 \in A$ and $1 \le k$, then $A \subseteq kA$. -/
theorem subset_iterSum_of_le {A : Finset G} (h0 : (0 : G) ∈ A) {k : ℕ} (hk : 1 ≤ k) :
    A ⊆ iterSum k A := by
  have h := iterSum_mono_of_zero_mem h0 hk
  rwa [iterSum_one] at h

/-- Multiplicativity of iterated Minkowski sums: $(mn)A = m(nA)$. -/
theorem iterSum_mul (m n : ℕ) (A : Finset G) :
    iterSum (m * n) A = iterSum m (iterSum n A) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, iterSum_add, ih, iterSum_succ]

end IterSum

end Finset

/-! ### 2. $s$-Proper Compression, Shrinking, and Conversion for `CenteredProgression` -/

namespace AddCommGroup.CenteredProgression

/-- Quantitative volume blowup factor for compressing a centered progression of dimension $d$
into an $s$-proper centered progression in a torsion-free abelian group. -/
def kProperCompressionBound (s : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 =>
    GeneralizedProgression.singleStepCompressionBound (d + 1) * max 1 s ^ (d + 1) *
      kProperCompressionBound s d

@[simp]
theorem kProperCompressionBound_zero (s : ℕ) : kProperCompressionBound s 0 = 1 := by rfl

theorem kProperCompressionBound_succ (s d : ℕ) :
    kProperCompressionBound s (d + 1) =
      GeneralizedProgression.singleStepCompressionBound (d + 1) * max 1 s ^ (d + 1) *
        kProperCompressionBound s d := by rfl

/-- The $s$-proper compression factor is always at least $1$. -/
theorem one_le_kProperCompressionBound (s : ℕ) : ∀ d : ℕ, 1 ≤ kProperCompressionBound s d
  | 0 => le_rfl
  | d + 1 => by
    rw [kProperCompressionBound_succ]
    exact Nat.mul_pos
      (Nat.mul_pos (GeneralizedProgression.one_le_singleStepCompressionBound (d + 1))
        (Nat.one_le_pow _ _ (le_max_left 1 s)))
      (one_le_kProperCompressionBound s d)

private theorem kProperCompressionBound_mono (s : ℕ) : Monotone (kProperCompressionBound s) :=
  monotone_nat_of_le_succ fun d ↦ by
    rw [kProperCompressionBound_succ]
    exact Nat.le_mul_of_pos_left _
      (Nat.mul_pos (GeneralizedProgression.one_le_singleStepCompressionBound (d + 1))
        (Nat.one_le_pow _ _ (le_max_left 1 s)))

private theorem dilate_volume_le {G : Type*} (Q : CenteredProgression G) {s : ℕ} (hs : 1 ≤ s) :
    (Q.dilate s).volume ≤ s ^ Q.dim * Q.volume := by
  rw [volume_def, volume_def]
  have hpow : s ^ Q.dim = ∏ _j : Fin Q.dim, s := by simp
  rw [hpow, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun j _ ↦ ?_
  change 2 * (s * Q.length j) + 1 ≤ s * (2 * Q.length j + 1)
  nlinarith

private theorem isKProper_of_dim_zero {G : Type*} [AddCommGroup G]
    {Q : CenteredProgression G} (h0 : Q.dim = 0) (s : ℕ) : Q.IsKProper s := by
  rw [isKProper_def, isProper_def]
  intro ℓ₁ _ ℓ₂ _ _
  ext j
  exact Fin.elim0 (h0 ▸ j)

/-- Every centered progression $Q$ in a torsion-free abelian group embeds into an $s$-proper
centered progression $Q'$ of dimension at most `Q.dim` and formal volume at most
`kProperCompressionBound s Q.dim * Q.volume`. -/
theorem exists_isKProper_subset_le_dim {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    {s : ℕ} (hs : 1 ≤ s) (Q : CenteredProgression G) :
    ∃ Q' : CenteredProgression G, Q.toFinset ⊆ Q'.toFinset ∧ Q'.IsKProper s ∧
      Q'.dim ≤ Q.dim ∧ Q'.volume ≤ kProperCompressionBound s Q.dim * Q.volume := by
  have hstrong : ∀ d : ℕ, ∀ R : CenteredProgression G, R.dim ≤ d →
      ∃ Q' : CenteredProgression G, R.toFinset ⊆ Q'.toFinset ∧ Q'.IsKProper s ∧
        Q'.dim ≤ R.dim ∧ Q'.volume ≤ kProperCompressionBound s R.dim * R.volume := by
    intro d
    induction d with
    | zero =>
      intro R hRd
      have hR0 : R.dim = 0 := Nat.eq_zero_of_le_zero hRd
      exact ⟨R, Finset.Subset.rfl, isKProper_of_dim_zero hR0 s, le_rfl, by
        rw [hR0, kProperCompressionBound_zero, one_mul]⟩
    | succ d ih =>
      intro R hRd
      by_cases hprop : R.IsKProper s
      · exact ⟨R, Finset.Subset.rfl, hprop, le_rfl,
          Nat.le_mul_of_pos_left _ (one_le_kProperCompressionBound s R.dim)⟩
      · have hnot : ¬ (R.dilate s).IsProper := by rwa [← isKProper_def]
        obtain ⟨Q₁, hsub₁, _, hdim₁, hvol₁⟩ := exists_drop_dim_of_not_isProper (R.dilate s) hnot
        rw [dilate_dim] at hdim₁ hvol₁
        obtain ⟨Q', hsub', hprop', hdim', hvol'⟩ := ih Q₁ (by omega)
        have hsubR : R.toFinset ⊆ (R.dilate s).toFinset := by
          simpa [dilate_one] using R.toFinset_dilate_mono hs
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.one_le_of_lt hdim₁))
        rw [Nat.succ_eq_add_one] at hk
        have hQ₁_vol : Q₁.volume ≤
            GeneralizedProgression.singleStepCompressionBound (k + 1) * max 1 s ^ (k + 1) *
              R.volume := by
          rw [← hk, max_eq_right hs]
          exact hvol₁.trans ((Nat.mul_le_mul_left _ (dilate_volume_le R hs)).trans_eq (by ring))
        refine ⟨Q', (hsubR.trans hsub₁).trans hsub', hprop', hdim'.trans hdim₁.le, ?_⟩
        calc Q'.volume ≤ kProperCompressionBound s Q₁.dim * Q₁.volume := hvol'
          _ ≤ kProperCompressionBound s k *
              (GeneralizedProgression.singleStepCompressionBound (k + 1) * max 1 s ^ (k + 1) *
                R.volume) := Nat.mul_le_mul (kProperCompressionBound_mono s (by omega)) hQ₁_vol
          _ = kProperCompressionBound s R.dim * R.volume := by
              rw [hk, kProperCompressionBound_succ]; ring
  exact hstrong Q.dim Q le_rfl

/-- Coordinatewise shrinking of a centered progression by integer division by $D$. -/
@[expose] def shrinkDiv {G : Type*} (Q : CenteredProgression G) (D : ℕ) :
    CenteredProgression G :=
  ⟨Q.dim, Q.step, fun i ↦ Q.length i / D⟩

theorem shrinkDiv_def {G : Type*} (Q : CenteredProgression G) (D : ℕ) :
    Q.shrinkDiv D = ⟨Q.dim, Q.step, fun i ↦ Q.length i / D⟩ := rfl

@[simp]
theorem shrinkDiv_dim {G : Type*} (Q : CenteredProgression G) (D : ℕ) :
    (Q.shrinkDiv D).dim = Q.dim := rfl

@[simp]
theorem shrinkDiv_step {G : Type*} (Q : CenteredProgression G) (D : ℕ) :
    (Q.shrinkDiv D).step = Q.step := rfl

@[simp]
theorem shrinkDiv_length {G : Type*} (Q : CenteredProgression G) (D : ℕ) (i : Fin Q.dim) :
    (Q.shrinkDiv D).length i = Q.length i / D := rfl

private theorem shrinkDiv_eval {G : Type*} [AddCommGroup G] (Q : CenteredProgression G) (D : ℕ)
    (ℓ : Fin (Q.shrinkDiv D).dim → ℤ) : (Q.shrinkDiv D).eval ℓ = Q.eval ℓ :=
  (eval_def (Q.shrinkDiv D) ℓ).trans (eval_def Q ℓ).symm

/-- If $Q$ is $2$-proper and all multiples $k \cdot a$ for $1 \le k \le D$ lie in $Q$, then
$a$ lies in the shrunken progression `Q.shrinkDiv D`. -/
theorem mem_shrinkDiv_toFinset_of_isKProper_two {G : Type*} [AddCommGroup G]
    {Q : CenteredProgression G} (hQ : Q.IsKProper 2) {D : ℕ} (hD : 1 ≤ D) {a : G}
    (ha : ∀ k : ℕ, 1 ≤ k → k ≤ D → k • a ∈ Q.toFinset) :
    a ∈ (Q.shrinkDiv D).toFinset := by
  obtain ⟨c, hc_le, hc_eval⟩ := mem_toFinset.mp (by simpa using ha 1 le_rfl hD)
  have hmul : ∀ k : ℕ, 1 ≤ k → k ≤ D → ∀ i : Fin Q.dim, |(k : ℤ) * c i| ≤ (Q.length i : ℤ) := by
    intro k
    induction k with
    | zero => intro h0; omega
    | succ k ih =>
      intro _ hkD
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · intro i; simpa using hc_le i
      · have ihk := ih hk_pos (by omega)
        obtain ⟨d, hd_le, hd_eval⟩ := mem_toFinset.mp (ha (k + 1) (by omega) hkD)
        let c' : Fin (Q.dilate 2).dim → ℤ := ((k + 1 : ℕ) : ℤ) • c
        let d' : Fin (Q.dilate 2).dim → ℤ := d
        have hc'_box : c' ∈ (Q.dilate 2).box := mem_box.mpr fun i ↦ by
          change |((k + 1 : ℕ) : ℤ) * c i| ≤ ((2 * Q.length i : ℕ) : ℤ)
          have hstep : ((k + 1 : ℕ) : ℤ) * c i = (k : ℤ) * c i + c i := by push_cast; ring
          rw [hstep]
          have h1 := ihk i
          have h2 := hc_le i
          push_cast
          linarith [abs_add_le ((k : ℤ) * c i) (c i)]
        have hd'_box : d' ∈ (Q.dilate 2).box := mem_box.mpr fun i ↦ by
          change |d i| ≤ ((2 * Q.length i : ℕ) : ℤ)
          have h1 := hd_le i
          push_cast
          linarith [abs_nonneg (d i)]
        have heval_eq : (Q.dilate 2).eval c' = (Q.dilate 2).eval d' := by
          rw [dilate_eval]
          change Q.eval (((k + 1 : ℕ) : ℤ) • c) = Q.eval d
          rw [eval_zsmul, hc_eval, hd_eval, natCast_zsmul]
        have hinj : Set.InjOn (Q.dilate 2).eval
            ((Q.dilate 2).box : Set (Fin (Q.dilate 2).dim → ℤ)) := by
          simpa [isKProper_def, isProper_def] using hQ
        have hcd : c' = d' := hinj hc'_box hd'_box heval_eq
        intro i
        have hci : ((k + 1 : ℕ) : ℤ) * c i = d i := congrFun hcd i
        rw [hci]
        exact hd_le i
  refine mem_toFinset.mpr ⟨c, fun i ↦ ?_, (shrinkDiv_eval Q D c).trans hc_eval⟩
  change |c i| ≤ ((Q.length i / D : ℕ) : ℤ)
  have hDi := hmul D hD le_rfl i
  have hmul_nat : D * (c i).natAbs ≤ Q.length i := by
    have h1 : ((D * (c i).natAbs : ℕ) : ℤ) ≤ (Q.length i : ℤ) := by
      simpa [Nat.cast_mul, abs_mul, Int.natCast_natAbs] using hDi
    exact_mod_cast h1
  have hdiv_nat : (c i).natAbs ≤ Q.length i / D :=
    (Nat.le_div_iff_mul_le (by omega : 0 < D)).mpr (by rwa [mul_comm])
  rw [← Int.natCast_natAbs]
  exact_mod_cast hdiv_nat

/-- Conversion of a `CenteredProgression` to a `ProbabilityTheory.SymmGAP` with identical
integer box and generators. -/
@[expose] def toSymmGAP {E : Type*} (Q : CenteredProgression E) :
    ProbabilityTheory.SymmGAP E Q.dim where
  dims j := (Q.length j : ℝ) + 1 / 2
  dims_pos j := by positivity
  gen := Q.step

private theorem floor_length_add_half (n : ℕ) : ⌊(n : ℝ) + 1 / 2⌋₊ = n := by
  rw [Nat.floor_eq_iff (by positivity)]
  constructor <;> linarith

private theorem mem_toSymmGAP_box_iff {E : Type*} (Q : CenteredProgression E)
    (m : Fin Q.dim → ℤ) : m ∈ Q.toSymmGAP.box ↔ m ∈ Q.box := by
  rw [ProbabilityTheory.SymmGAP.mem_box_iff_int_Icc, mem_box]
  refine forall_congr' fun j ↦ ?_
  simp only [toSymmGAP, floor_length_add_half, Finset.mem_Icc, abs_le]

private theorem toSymmGAP_eval_eq {E : Type*} [AddCommGroup E] (Q : CenteredProgression E)
    (m : Fin Q.dim → ℤ) : Q.toSymmGAP.eval m = Q.eval m := by
  rw [ProbabilityTheory.SymmGAP.eval_apply, eval_def]
  rfl

/-- `toSymmGAP` preserves the underlying set of elements. -/
theorem toSymmGAP_image {E : Type*} [AddCommGroup E] (Q : CenteredProgression E) :
    Q.toSymmGAP.image = Q.toSet := by
  ext x
  rw [ProbabilityTheory.SymmGAP.image_def, toSet_def]
  simp only [Set.mem_image, Finset.mem_coe, mem_toSymmGAP_box_iff, toSymmGAP_eval_eq]

/-- `toSymmGAP` preserves properness. -/
theorem toSymmGAP_isProper_iff {E : Type*} [AddCommGroup E] (Q : CenteredProgression E) :
    Q.toSymmGAP.IsProper ↔ Q.IsProper := by
  rw [ProbabilityTheory.SymmGAP.isProper_def, isProper_def]
  have hbox : Q.toSymmGAP.box = (Q.box : Set (Fin Q.dim → ℤ)) := by
    ext m; exact mem_toSymmGAP_box_iff Q m
  rw [hbox]
  refine ⟨fun h a ha b hb hab ↦ h ha hb ?_, fun h a ha b hb hab ↦ h ha hb ?_⟩
  · rwa [toSymmGAP_eval_eq, toSymmGAP_eval_eq]
  · rwa [← toSymmGAP_eval_eq, ← toSymmGAP_eval_eq]

/-- `toSymmGAP` preserves cardinality. -/
theorem toSymmGAP_size {E : Type*} [AddCommGroup E] (Q : CenteredProgression E) :
    Q.toSymmGAP.size = #Q.toFinset := by
  rw [ProbabilityTheory.SymmGAP.size_def, toSymmGAP_image, ← coe_toFinset, Set.ncard_coe_finset]

private theorem iterSum_toFinset_eq_dilate {G : Type*} [AddCommGroup G] [DecidableEq G]
    (P : CenteredProgression G) : ∀ k : ℕ, Finset.iterSum k P.toFinset = (P.dilate k).toFinset
  | 0 => by
    rw [Finset.iterSum_zero, toFinset_eq_image, box_dilate_zero, Finset.image_singleton]
    congr 1
    exact (eval_zero (P.dilate 0)).symm
  | k + 1 => by
    rw [Finset.iterSum_succ, iterSum_toFinset_eq_dilate P k]
    have h1 : P.toFinset = (P.dilate 1).toFinset := by rw [dilate_one]
    rw [h1, dilate_toFinset_add_dilate_toFinset]

private theorem iterSum_shrinkDiv_subset {G : Type*} [AddCommGroup G] [DecidableEq G]
    (Q : CenteredProgression G) (D : ℕ) :
    Finset.iterSum D (Q.shrinkDiv D).toFinset ⊆ Q.toFinset := by
  rw [iterSum_toFinset_eq_dilate]
  intro x hx
  obtain ⟨ℓ, hℓ, hev⟩ := mem_toFinset.mp hx
  refine mem_toFinset.mpr ⟨ℓ, fun j ↦ ?_, ?_⟩
  · have hj : |ℓ j| ≤ ((D * (Q.length j / D) : ℕ) : ℤ) := hℓ j
    exact hj.trans (by exact_mod_cast Nat.mul_div_le (Q.length j) D)
  · rwa [← shrinkDiv_eval Q D ℓ, ← dilate_eval (Q.shrinkDiv D) D]

end AddCommGroup.CenteredProgression

/-! ### 3. Euclidean Volume Growth, Homogeneity, Coarsening, and Long-Range Freiman -/

namespace ProbabilityTheory

private theorem finset_add_ball_eq_biUnion {d : ℕ} (A : Finset (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    (A : Set (EuclideanSpace ℝ (Fin d))) + Metric.ball 0 r = ⋃ a ∈ A, Metric.ball a r := by
  ext x
  simp only [Set.mem_add, Finset.mem_coe, Metric.mem_ball, dist_zero_right, Set.mem_iUnion,
    exists_prop]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, ha, by simpa [← h, dist_eq_norm] using hb⟩,
    fun ⟨a, ha, hxa⟩ ↦ ⟨a, ha, x - a, by simpa [dist_eq_norm] using hxa, add_sub_cancel a x⟩⟩

private theorem volume_finset_add_ball_ne_top {d : ℕ} (A : Finset (EuclideanSpace ℝ (Fin d)))
    (r : ℝ) : volume ((A : Set (EuclideanSpace ℝ (Fin d))) + Metric.ball 0 r) ≠ ⊤ := by
  rw [finset_add_ball_eq_biUnion]
  exact ((measure_biUnion_finset_le A _).trans_lt
    (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_ball_lt_top)).ne

private theorem volume_real_ball_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    volume.real (Metric.ball x r) =
      r ^ d * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [Measure.real, Measure.addHaar_ball_of_pos volume x hr, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le d), Measure.real]

private theorem volume_real_ball_pos {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {r : ℝ} (hr : 0 < r) :
    0 < volume.real (Metric.ball x r) := by
  rw [Measure.real]
  exact ENNReal.toReal_pos
    ((Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hr)).ne')
    measure_ball_lt_top.ne

private theorem isAddTorsionFree_euclideanSpace (d : ℕ) :
    IsAddTorsionFree (EuclideanSpace ℝ (Fin d)) :=
  ⟨fun {n} hn {a b} _ hab ↦ by
    ext i
    have hi : n • a i = n • b i := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) hab
    rw [nsmul_eq_mul, nsmul_eq_mul] at hi
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn) hi⟩

/-- **Directional volume growth for iterated Minkowski sums**: if a symmetric finite set
$Y \subset \mathbb{R}^d$ contains $0$ and a vector of norm at least $r > 0$, then for every
$k \ge 1$ the $r/2$-neighborhood of $kY$ has volume at least $(k/2)$ times the volume of the
$r/2$-neighborhood of $Y$. -/
theorem volume_iterSum_add_ball_ge {d : ℕ} [DecidableEq (EuclideanSpace ℝ (Fin d))]
    {Y : Finset (EuclideanSpace ℝ (Fin d))}
    (h0 : (0 : EuclideanSpace ℝ (Fin d)) ∈ Y) (hsymm : ∀ y ∈ Y, -y ∈ Y)
    {r : ℝ} (hr : 0 < r) (hw : ∃ w ∈ Y, r ≤ ‖w‖) {k : ℕ} (hk : 1 ≤ k) :
    ((k : ℝ) / 2) *
        MeasureTheory.volume.real
          ((Y : Set _) + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / 2)) ≤
      MeasureTheory.volume.real
        ((Finset.iterSum k Y : Set _) + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (r / 2)) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨w, hwY, hwr⟩ := hw
  have hw_pos : 0 < ‖w‖ := hr.trans_le hwr
  let u : E := ‖w‖⁻¹ • w
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw_pos.le), inv_mul_cancel₀ hw_pos.ne']
  have huw : ⟪u, w⟫ = ‖w‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
      inv_mul_cancel₀ hw_pos.ne', one_mul]
  obtain ⟨y_max, hy_max_mem, hy_max⟩ := Y.exists_max_image (fun y ↦ ⟪u, y⟫) ⟨0, h0⟩
  let R : ℝ := ⟪u, y_max⟫
  have hR_ge : r ≤ R := hwr.trans (huw ▸ hy_max w hwY)
  have habs_le : ∀ y ∈ Y, |⟪u, y⟫| ≤ R := fun y hy ↦ by
    rw [abs_le]
    have hneg := hy_max (-y) (hsymm y hy)
    rw [inner_neg_right] at hneg
    exact ⟨by linarith, hy_max y hy⟩
  let S : Set E := (Y : Set E) + Metric.ball 0 (r / 2)
  let m : ℕ := (k + 1) / 2
  let t : ℕ → E := fun i ↦ (2 * i) • y_max + (k - 1 - 2 * i) • (-y_max)
  have ht_inner : ∀ i < m, ⟪u, t i⟫ = (4 * (i : ℝ) - ((k : ℝ) - 1)) * R := fun i hi ↦ by
    have h2i : 2 * i ≤ k - 1 := by omega
    simp only [t, inner_add_right, ← Nat.cast_smul_eq_nsmul ℝ, real_inner_smul_right,
      inner_neg_right, R]
    have h1r : (2 * (i : ℝ)) + ((k - 1 - 2 * i : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_sub_cancel' h2i
    have h2r : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk
    have hsub : ((k - 1 - 2 * i : ℕ) : ℝ) = (k : ℝ) - 1 - 2 * (i : ℝ) := by linarith
    rw [hsub]; push_cast; ring
  have hsub_piece : ∀ i ∈ Finset.range m,
      (fun z ↦ t i + z) '' S ⊆ (Finset.iterSum k Y : Set E) + Metric.ball 0 (r / 2) := by
    rintro i hi _ ⟨w', ⟨y, hyY, b, hb, rfl⟩, rfl⟩
    have him : i < m := Finset.mem_range.mp hi
    have hti_y : t i + y ∈ Finset.iterSum k Y := by
      have hsum_k : 2 * i + (k - 1 - 2 * i) + 1 = k := by omega
      rw [← hsum_k, Finset.iterSum_add, Finset.iterSum_add, Finset.iterSum_one]
      exact Finset.mem_add.mpr ⟨t i, Finset.mem_add.mpr
        ⟨(2 * i) • y_max, Finset.nsmul_mem_iterSum hy_max_mem _,
         (k - 1 - 2 * i) • (-y_max), Finset.nsmul_mem_iterSum (hsymm y_max hy_max_mem) _, rfl⟩,
        y, Finset.mem_coe.mp hyY, rfl⟩
    exact ⟨t i + y, Finset.mem_coe.mpr hti_y, b, hb, by abel⟩
  have hinner_bounds : ∀ i z, z ∈ (fun x ↦ t i + x) '' S →
      ⟪u, t i⟫ - R - r / 2 < ⟪u, z⟫ ∧ ⟪u, z⟫ < ⟪u, t i⟫ + R + r / 2 := by
    rintro i _ ⟨w', ⟨y, hyY, b, hb, rfl⟩, rfl⟩
    have hy_bd := abs_le.mp (habs_le y (Finset.mem_coe.mp hyY))
    have hb_bd : |⟪u, b⟫| < r / 2 := by
      calc |⟪u, b⟫| ≤ ‖u‖ * ‖b‖ := abs_real_inner_le_norm u b
        _ = ‖b‖ := by rw [hu_norm, one_mul]
        _ < r / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hb
    have hb_lt := abs_lt.mp hb_bd
    simp only [inner_add_right]
    constructor <;> linarith
  have hdisj : Set.PairwiseDisjoint (Finset.range m : Set ℕ) (fun i ↦ (fun z ↦ t i + z) '' S) := by
    intro i₁ hi₁ i₂ hi₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨h1l, h1u⟩ := hinner_bounds i₁ z hz₁
    obtain ⟨h2l, h2u⟩ := hinner_bounds i₂ z hz₂
    have ht1 := ht_inner i₁ (Finset.mem_range.mp hi₁)
    have ht2 := ht_inner i₂ (Finset.mem_range.mp hi₂)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (i₁ : ℝ) + 1 ≤ (i₂ : ℝ) := by exact_mod_cast hlt
      nlinarith
    · have : (i₂ : ℝ) + 1 ≤ (i₁ : ℝ) := by exact_mod_cast hgt
      nlinarith
  have hpre : ∀ i : ℕ, (fun z ↦ t i + z) '' S = (fun z ↦ (-t i) + z) ⁻¹' S := fun i ↦ by
    ext z; simp only [Set.mem_image, Set.mem_preimage]
    exact ⟨fun ⟨w', hw', h⟩ ↦ by rwa [← h, neg_add_cancel_left], fun h ↦ ⟨-t i + z, h, by abel⟩⟩
  have hvol_shift : ∀ i : ℕ, volume ((fun z ↦ t i + z) '' S) = volume S := fun i ↦ by
    rw [hpre]; exact measure_preimage_add volume (-t i) S
  have hsum_eq : volume.real (⋃ i ∈ Finset.range m, (fun z ↦ t i + z) '' S) =
      (m : ℝ) * volume.real S := by
    rw [measureReal_biUnion_finset hdisj
      (fun i _ ↦ hpre i ▸ (Metric.isOpen_ball.add_left).measurableSet.preimage
        (measurable_const_add (-t i)))
      (fun i _ ↦ hvol_shift i ▸ volume_finset_add_ball_ne_top Y (r / 2))]
    simp only [Measure.real, hvol_shift, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hm_ge : (k : ℝ) / 2 ≤ (m : ℝ) := by
    have : (k : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : k ≤ 2 * m)
    linarith
  calc ((k : ℝ) / 2) * volume.real S
      ≤ (m : ℝ) * volume.real S := mul_le_mul_of_nonneg_right hm_ge measureReal_nonneg
    _ = volume.real (⋃ i ∈ Finset.range m, (fun z ↦ t i + z) '' S) := hsum_eq.symm
    _ ≤ volume.real ((Finset.iterSum k Y : Set E) + Metric.ball 0 (r / 2)) :=
        measureReal_mono (Set.iUnion₂_subset hsub_piece)
          (volume_finset_add_ball_ne_top (Finset.iterSum k Y) (r / 2))

private theorem exists_maximal_separated {E : Type*} [PseudoMetricSpace E]
    (A : Finset E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ S ⊆ A, (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y) ∧
      (∀ a ∈ A, ∃ s ∈ S, dist a s < δ) := by
  classical
  let C := A.powerset.filter (fun S ↦ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ dist x y)
  obtain ⟨S, hSC, hSmax⟩ := C.exists_max_image Finset.card ⟨∅, by simp [C]⟩
  simp only [C, Finset.mem_filter, Finset.mem_powerset] at hSC
  refine ⟨S, hSC.1, hSC.2, fun a ha ↦ ?_⟩
  by_contra hnone
  push Not at hnone
  have haS : a ∉ S := fun haS ↦ by linarith [dist_self a ▸ hnone a haS]
  have hinsC : insert a S ∈ C := by
    simp only [C, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.insert_subset ha hSC.1, fun x hx y hy hxy ↦ ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxS <;>
      rcases Finset.mem_insert.mp hy with rfl | hyS
    · exact absurd rfl hxy
    · exact hnone y hyS
    · rw [dist_comm]; exact hnone x hxS
    · exact hSC.2 x hxS y hyS hxy
  have hle := hSmax (insert a S) hinsC
  rw [Finset.card_insert_of_notMem haS] at hle
  omega

private theorem card_mul_ball_le_volume_add_ball {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {δ : ℝ}
    (hsep : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → δ ≤ dist s₁ s₂)
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU_fin : volume U ≠ ⊤)
    (hsub : ∀ s ∈ S, Metric.ball s (δ / 2) ⊆ U) :
    (#S : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (δ / 2)) ≤
      volume.real U := by
  have hdisj : Set.PairwiseDisjoint (S : Set (EuclideanSpace ℝ (Fin d)))
      (fun s ↦ Metric.ball s (δ / 2)) := by
    intro s₁ hs₁ s₂ hs₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro x hx₁ hx₂
    rw [Metric.mem_ball] at hx₁ hx₂
    have h12 := hsep s₁ (Finset.mem_coe.mp hs₁) s₂ (Finset.mem_coe.mp hs₂) hne
    have htri := dist_triangle s₁ x s₂
    rw [dist_comm s₁ x] at htri
    linarith
  have hsum : volume.real (⋃ s ∈ S, Metric.ball s (δ / 2)) =
      (#S : ℝ) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (δ / 2)) := by
    rw [measureReal_biUnion_finset hdisj (fun _ _ ↦ Metric.isOpen_ball.measurableSet)
      (fun _ _ ↦ measure_ball_lt_top.ne)]
    simp only [Measure.real, Measure.addHaar_ball_center, Finset.sum_const, nsmul_eq_mul]
  rw [← hsum]
  exact measureReal_mono (Set.iUnion₂_subset hsub) hU_fin

private theorem card_le_of_separated_subset_closedBall {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))} {δ ρ : ℝ} (hδ : 0 < δ) (hρ : 0 ≤ ρ)
    (hsep : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → δ ≤ dist s₁ s₂)
    {y : EuclideanSpace ℝ (Fin d)} (hsub : ∀ s ∈ S, dist s y ≤ ρ) :
    (#S : ℝ) ≤ (2 * ρ / δ + 1) ^ d := by
  have hvol := card_mul_ball_le_volume_add_ball (U := Metric.ball y (ρ + δ / 2))
    hsep measure_ball_lt_top.ne fun s hs x hx ↦ by
      rw [Metric.mem_ball] at hx ⊢
      linarith [dist_triangle x s y, hsub s hs]
  rw [volume_real_ball_eq (0 : EuclideanSpace ℝ (Fin d)) (by positivity : 0 < δ / 2),
    volume_real_ball_eq y (by positivity : 0 < ρ + δ / 2)] at hvol
  have hv1 : 0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    volume_real_ball_pos 0 zero_lt_one
  have hpow_le : (#S : ℝ) * (δ / 2) ^ d ≤ (ρ + δ / 2) ^ d := by nlinarith
  have hdiv : (#S : ℝ) ≤ ((ρ + δ / 2) / (δ / 2)) ^ d := by
    rw [div_pow, le_div_iff₀ (pow_pos (by positivity) d)]
    exact hpow_le
  have heq : (ρ + δ / 2) / (δ / 2) = 2 * ρ / δ + 1 := by field_simp
  rwa [heq] at hdiv

/-- **Homogeneity volume transfer for centered progressions**: if $Y \subseteq Q$ and
$|3Q| \le F |Y|$, then the $1/2$-neighborhood of $Q$ has volume at most $20^d F$ times the
volume of the $1/4$-neighborhood of $Y$. -/
theorem volume_gap_le_of_subset_homogeneity {d : ℕ}
    (Q : AddCommGroup.CenteredProgression (EuclideanSpace ℝ (Fin d)))
    {Y : Finset (EuclideanSpace ℝ (Fin d))} (hYQ : Y ⊆ Q.toFinset)
    {F : ℝ} (hF : 0 < F) (hcard : (#(Q.dilate 3).toFinset : ℝ) ≤ F * #Y) :
    MeasureTheory.volume.real (Q.toSet + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 2)) ≤
      (20 : ℝ) ^ d * F *
        MeasureTheory.volume.real
          ((Y : Set _) + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 4)) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let W : Finset E := (Q.toFinset - Q.toFinset).filter (fun w ↦ ‖w‖ ≤ 1 / 2)
  have h0W : (0 : E) ∈ W := Finset.mem_filter.mpr
    ⟨Finset.mem_sub.mpr ⟨0, Q.zero_mem_toFinset, 0, Q.zero_mem_toFinset, sub_zero 0⟩, by simp⟩
  have hW_pos : (0 : ℝ) < (#W : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨0, h0W⟩
  obtain ⟨T, hTY, hTsep, hTcov⟩ := exists_maximal_separated Y (by norm_num : (0 : ℝ) < 1 / 4)
  have hY_sub_TW : Y ⊆ T + W := fun y hy ↦ by
    obtain ⟨t, htT, hyt⟩ := hTcov y hy
    refine Finset.mem_add.mpr ⟨t, htT, y - t, Finset.mem_filter.mpr
      ⟨Finset.mem_sub.mpr ⟨y, hYQ hy, t, hYQ (hTY htT), rfl⟩, by rw [← dist_eq_norm]; linarith⟩,
      add_sub_cancel t y⟩
  have hcardY : (#Y : ℝ) ≤ (#T : ℝ) * (#W : ℝ) := by
    exact_mod_cast (Finset.card_le_card hY_sub_TW).trans Finset.card_add_le
  have hT_vol : (#T : ℝ) * volume.real (Metric.ball (0 : E) (1 / 8)) ≤
      volume.real ((Y : Set E) + Metric.ball 0 (1 / 4)) := by
    rw [show (1 / 8 : ℝ) = (1 / 4) / 2 by norm_num]
    exact card_mul_ball_le_volume_add_ball hTsep (volume_finset_add_ball_ne_top Y (1 / 4))
      fun t ht x hx ↦ by
        rw [Metric.mem_ball, dist_eq_norm] at hx
        exact ⟨t, Finset.mem_coe.mpr (hTY ht), x - t,
          by rw [Metric.mem_ball, dist_zero_right]; linarith, add_sub_cancel t x⟩
  obtain ⟨S, hSQ, hSsep, hScov⟩ :=
    exists_maximal_separated Q.toFinset (by norm_num : (0 : ℝ) < 2)
  have hSW_card : #S * #W ≤ #(Q.dilate 3).toFinset := by
    let f : E × E → E := fun p ↦ p.1 + p.2
    have himg_sub : (S ×ˢ W).image f ⊆ (Q.dilate 3).toFinset := by
      intro x hx
      obtain ⟨⟨s, w⟩, hsw, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hsS, hwW⟩ := Finset.mem_product.mp hsw
      have hsQ : s ∈ (Q.dilate 1).toFinset := by simpa [Q.dilate_one] using hSQ hsS
      have hw2 : w ∈ (Q.dilate 2).toFinset :=
        Q.toFinset_sub_toFinset ▸ (Finset.mem_filter.mp hwW).1
      rw [show (3 : ℕ) = 1 + 2 from rfl, ← Q.dilate_toFinset_add_dilate_toFinset 1 2]
      exact Finset.mem_add.mpr ⟨s, hsQ, w, hw2, rfl⟩
    have hinj : Set.InjOn f ((S ×ˢ W : Finset (E × E)) : Set (E × E)) := by
      rintro ⟨s₁, w₁⟩ h₁ ⟨s₂, w₂⟩ h₂ heq
      rw [Finset.mem_coe, Finset.mem_product] at h₁ h₂
      have hs_eq : s₁ = s₂ := by
        by_contra hne
        have h2 := hSsep s₁ h₁.1 s₂ h₂.1 hne
        have hdiff : s₁ - s₂ = w₂ - w₁ :=
          sub_eq_sub_iff_add_eq_add.mpr (by dsimp only [f] at heq; rw [heq, add_comm])
        have hle : dist s₁ s₂ ≤ 1 := by
          rw [dist_eq_norm, hdiff]
          linarith [norm_sub_le w₂ w₁, (Finset.mem_filter.mp h₁.2).2,
            (Finset.mem_filter.mp h₂.2).2]
        linarith
      subst hs_eq
      exact Prod.ext rfl (add_left_cancel heq)
    calc #S * #W = #(S ×ˢ W) := (Finset.card_product S W).symm
      _ = #((S ×ˢ W).image f) := (Finset.card_image_of_injOn hinj).symm
      _ ≤ #(Q.dilate 3).toFinset := Finset.card_le_card himg_sub
  have hS_le_FT : (#S : ℝ) ≤ F * (#T : ℝ) := by
    have hSWr : (#S : ℝ) * (#W : ℝ) ≤ (#(Q.dilate 3).toFinset : ℝ) := by exact_mod_cast hSW_card
    exact le_of_mul_le_mul_right (by
      calc (#S : ℝ) * (#W : ℝ) ≤ F * (#Y : ℝ) := hSWr.trans hcard
        _ ≤ F * ((#T : ℝ) * (#W : ℝ)) := mul_le_mul_of_nonneg_left hcardY hF.le
        _ = (F * (#T : ℝ)) * (#W : ℝ) := by ring) hW_pos
  have hQ_cov : Q.toSet + Metric.ball (0 : E) (1 / 2) ⊆ ⋃ s ∈ S, Metric.ball s (5 / 2) := by
    rintro _ ⟨q, hq, b, hb, rfl⟩
    obtain ⟨s, hsS, hqs⟩ := hScov q (by rwa [← Q.coe_toFinset] at hq)
    rw [Metric.mem_ball, dist_zero_right] at hb
    refine Set.mem_biUnion hsS ?_
    rw [Metric.mem_ball, dist_eq_norm, show q + b - s = (q - s) + b by abel]
    linarith [norm_add_le (q - s) b, dist_eq_norm q s]
  have hQ_vol : volume.real (Q.toSet + Metric.ball (0 : E) (1 / 2)) ≤
      (#S : ℝ) * volume.real (Metric.ball (0 : E) (5 / 2)) := by
    have hfin : volume (⋃ s ∈ S, Metric.ball s (5 / 2)) ≠ ⊤ :=
      ((measure_biUnion_finset_le S _).trans_lt
        (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_ball_lt_top)).ne
    calc volume.real (Q.toSet + Metric.ball (0 : E) (1 / 2))
        ≤ volume.real (⋃ s ∈ S, Metric.ball s (5 / 2)) := measureReal_mono hQ_cov hfin
      _ ≤ ∑ s ∈ S, volume.real (Metric.ball s (5 / 2)) := measureReal_biUnion_finset_le S _
      _ = (#S : ℝ) * volume.real (Metric.ball (0 : E) (5 / 2)) := by
          simp only [Measure.real, Measure.addHaar_ball_center, Finset.sum_const, nsmul_eq_mul]
  have hball_ratio : volume.real (Metric.ball (0 : E) (5 / 2)) =
      (20 : ℝ) ^ d * volume.real (Metric.ball (0 : E) (1 / 8)) := by
    rw [volume_real_ball_eq (0 : E) (by norm_num : (0 : ℝ) < 5 / 2),
      volume_real_ball_eq (0 : E) (by norm_num : (0 : ℝ) < 1 / 8), ← mul_assoc, ← mul_pow]
    norm_num
  calc volume.real (Q.toSet + Metric.ball (0 : E) (1 / 2))
      ≤ (#S : ℝ) * ((20 : ℝ) ^ d * volume.real (Metric.ball (0 : E) (1 / 8))) :=
        hball_ratio ▸ hQ_vol
    _ ≤ (F * (#T : ℝ)) * ((20 : ℝ) ^ d * volume.real (Metric.ball (0 : E) (1 / 8))) :=
        mul_le_mul_of_nonneg_right hS_le_FT (by positivity)
    _ = (20 : ℝ) ^ d * F * ((#T : ℝ) * volume.real (Metric.ball (0 : E) (1 / 8))) := by ring
    _ ≤ (20 : ℝ) ^ d * F * volume.real ((Y : Set E) + Metric.ball 0 (1 / 4)) :=
        mul_le_mul_of_nonneg_left hT_vol (by positivity)

/-! #### Grid rounding helpers -/

private def gridRound {d : ℕ} (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (round (x i / δ) : ℝ) * δ)

private theorem gridRound_zero {d : ℕ} (δ : ℝ) :
    gridRound δ (0 : EuclideanSpace ℝ (Fin d)) = 0 := by ext i; simp [gridRound]

private theorem norm_sub_gridRound_le {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖x - gridRound δ x‖ ≤ Real.sqrt d * δ / 2 := by
  have hcoord : ∀ i : Fin d, ‖(x - gridRound δ x) i‖ ≤ δ / 2 := fun i ↦ by
    simp only [PiLp.sub_apply, gridRound, Real.norm_eq_abs]
    have heq : x i - (round (x i / δ) : ℝ) * δ = (x i / δ - (round (x i / δ) : ℝ)) * δ := by
      field_simp
    rw [heq, abs_mul, abs_of_pos hδ]
    nlinarith [abs_sub_round (x i / δ)]
  have hsq : ‖x - gridRound δ x‖ ^ 2 ≤ (Real.sqrt d * δ / 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin d, ‖(x - gridRound δ x) i‖ ^ 2
        ≤ ∑ _i : Fin d, (δ / 2) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcoord i) 2
      _ = (d : ℝ) * (δ / 2) ^ 2 := by simp
      _ = (Real.sqrt d * δ / 2) ^ 2 := by
          rw [mul_div_assoc, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
  have hrhs : 0 ≤ Real.sqrt d * δ / 2 := by positivity
  nlinarith [norm_nonneg (x - gridRound δ x)]

private def isGridPoint {d : ℕ} (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ m : Fin d → ℤ, ∀ i : Fin d, x i = (m i : ℝ) * δ

private theorem isGridPoint_gridRound {d : ℕ} (δ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    isGridPoint δ (gridRound δ x) := ⟨fun i ↦ round (x i / δ), fun _ ↦ rfl⟩

private theorem isGridPoint_neg {d : ℕ} {δ : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : isGridPoint δ x) : isGridPoint δ (-x) :=
  let ⟨m, hm⟩ := hx; ⟨-m, fun i ↦ by simp [hm i]⟩

private theorem isGridPoint_add {d : ℕ} {δ : ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : isGridPoint δ x) (hy : isGridPoint δ y) : isGridPoint δ (x + y) :=
  let ⟨m, hm⟩ := hx; let ⟨n, hn⟩ := hy; ⟨m + n, fun i ↦ by simp [hm i, hn i, add_mul]⟩

private theorem isGridPoint_iterSum {d : ℕ} {δ : ℝ} {A : Finset (EuclideanSpace ℝ (Fin d))}
    [DecidableEq (EuclideanSpace ℝ (Fin d))]
    (hA : ∀ a ∈ A, isGridPoint δ a) : ∀ k x, x ∈ Finset.iterSum k A → isGridPoint δ x
  | 0, x, hx => by
    simp only [Finset.iterSum_zero, Finset.mem_singleton] at hx
    exact ⟨0, fun _ ↦ by simp [hx]⟩
  | k + 1, x, hx => by
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
    exact isGridPoint_add (isGridPoint_iterSum hA k u hu) (hA v hv)

private theorem dist_ge_of_isGridPoint {d : ℕ} {δ : ℝ} (hδ : 0 < δ)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : isGridPoint δ x) (hy : isGridPoint δ y)
    (hne : x ≠ y) : δ ≤ dist x y := by
  obtain ⟨m, hm⟩ := hx; obtain ⟨n, hn⟩ := hy
  have hex : ∃ i : Fin d, m i ≠ n i := by
    by_contra hall; push Not at hall
    exact hne (by ext i; rw [hm i, hn i, hall i])
  obtain ⟨i, hi⟩ := hex
  have habs_int : (1 : ℝ) ≤ |(m i : ℝ) - (n i : ℝ)| := by
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
  have hcoord : δ ≤ ‖(x - y) i‖ := by
    rw [PiLp.sub_apply, hm i, hn i, ← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hδ]
    nlinarith
  rw [dist_eq_norm]
  exact hcoord.trans (PiLp.norm_apply_le (x - y) i)

private theorem exists_translates_cover_dilate_two {G : Type*} [AddCommGroup G] [DecidableEq G]
    (P : AddCommGroup.CenteredProgression G) :
    ∃ S : Finset G, #S ≤ 3 ^ P.dim ∧ (P.dilate 2).toFinset ⊆ S + P.toFinset := by
  let signs : Finset (Fin P.dim → ℤ) := Fintype.piFinset fun _ ↦ ({-1, 0, 1} : Finset ℤ)
  let S : Finset G := signs.image fun s ↦ P.eval fun j ↦ s j * (P.length j : ℤ)
  refine ⟨S, Finset.card_image_le.trans (by rw [Fintype.card_piFinset]; simp), fun x hx ↦ ?_⟩
  obtain ⟨ℓ, hℓ, rfl⟩ := AddCommGroup.CenteredProgression.mem_toFinset.mp hx
  let s : Fin P.dim → ℤ := fun j ↦
    if (P.length j : ℤ) < ℓ j then 1 else if ℓ j < -(P.length j : ℤ) then -1 else 0
  let r : Fin P.dim → ℤ := fun j ↦ ℓ j - s j * (P.length j : ℤ)
  have hs_mem : s ∈ signs := Fintype.mem_piFinset.mpr fun j ↦ by dsimp only [s]; split_ifs <;> simp
  have hr_le : ∀ j : Fin P.dim, |r j| ≤ (P.length j : ℤ) := fun j ↦ by
    have hj : |ℓ j| ≤ ((2 * P.length j : ℕ) : ℤ) := hℓ j
    push_cast at hj; rw [abs_le] at hj ⊢; dsimp only [r, s]
    split_ifs <;> constructor <;> linarith
  have heq : (P.dilate 2).eval ℓ = P.eval (fun j ↦ s j * (P.length j : ℤ)) + P.eval r := by
    rw [AddCommGroup.CenteredProgression.dilate_eval, ← P.eval_add]
    congr 1; ext j
    change ℓ j = s j * (P.length j : ℤ) + (ℓ j - s j * (P.length j : ℤ))
    ring
  rw [heq]
  exact Finset.mem_add.mpr ⟨_, Finset.mem_image_of_mem _ hs_mem, _, P.eval_mem_toFinset hr_le, rfl⟩

/-- **Coarsening of a bounded-rank centered progression in $\mathbb{R}^d$**: every centered
progression $P_1$ of dimension at most $r$ can be approximated within distance $1/4$ by a
proper centered progression $P_2$ of dimension at most $R(d, r)$ and cardinality at most
$C(d, r) \cdot \mathrm{vol}(P_1 + B(0, 1/4))$. -/
theorem exists_coarsened_proper_gap {d : ℕ} (hd : 1 ≤ d) (r : ℕ) :
    ∃ (R : ℕ) (C : ℝ), 0 < C ∧
      ∀ (P₁ : AddCommGroup.CenteredProgression (EuclideanSpace ℝ (Fin d))),
        P₁.dim ≤ r →
        ∃ P₂ : AddCommGroup.CenteredProgression (EuclideanSpace ℝ (Fin d)),
          P₂.dim ≤ R ∧ P₂.IsProper ∧
          (∀ x ∈ P₁.toFinset, ∃ y ∈ P₂.toFinset, ‖x - y‖ ≤ 1 / 4) ∧
          (#P₂.toFinset : ℝ) ≤
            C * MeasureTheory.volume.real
              (P₁.toSet + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 4)) := by
  classical
  have := isAddTorsionFree_euclideanSpace d
  let E := EuclideanSpace ℝ (Fin d)
  have hd_pos : (0 : ℝ) < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  have hd_ge1 : (1 : ℝ) ≤ Real.sqrt d := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg d)]; exact_mod_cast hd
  let δ : ℝ := 1 / (8 * Real.sqrt d)
  have hδ : 0 < δ := by positivity
  have herr : Real.sqrt d * δ / 2 ≤ 1 / 8 := by
    have : Real.sqrt d * δ / 2 = 1 / 16 := by simp only [δ]; field_simp; ring
    linarith
  have hδ_half : δ / 2 ≤ 1 / 8 := by
    have h1 : 1 / (16 * Real.sqrt d) ≤ 1 / 16 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have : δ / 2 = 1 / (16 * Real.sqrt d) := by simp only [δ]; ring
    linarith
  let K : ℝ := (3 : ℝ) ^ r * (3 / (4 * δ) + 1) ^ d
  let vball : ℝ := volume.real (Metric.ball (0 : E) (δ / 2))
  have hvball_pos : 0 < vball := volume_real_ball_pos 0 (by positivity)
  let C : ℝ := AddCommGroup.freimanCenteredVolBound K / vball
  refine ⟨AddCommGroup.freimanDimBound K, C,
    div_pos (AddCommGroup.freimanCenteredVolBound_pos K) hvball_pos, fun P₁ hP₁_dim ↦ ?_⟩
  let Z : Finset E := P₁.toFinset.image (gridRound δ)
  have h0Z : (0 : E) ∈ Z := by
    rw [← gridRound_zero (d := d) δ]; exact Finset.mem_image_of_mem _ P₁.zero_mem_toFinset
  have hZ_grid : ∀ z ∈ Z, isGridPoint δ z := fun z hz ↦ by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hz; exact isGridPoint_gridRound δ x
  have hZ_sep : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → δ ≤ dist z₁ z₂ :=
    fun z₁ hz₁ z₂ hz₂ hne ↦ dist_ge_of_isGridPoint hδ (hZ_grid z₁ hz₁) (hZ_grid z₂ hz₂) hne
  have hZ_vol : (#Z : ℝ) * vball ≤ volume.real (P₁.toSet + Metric.ball 0 (1 / 4)) := by
    refine card_mul_ball_le_volume_add_ball hZ_sep
      (P₁.coe_toFinset ▸ volume_finset_add_ball_ne_top P₁.toFinset (1 / 4)) fun z hz u hu ↦ ?_
    obtain ⟨x, hxP₁, rfl⟩ := Finset.mem_image.mp hz
    rw [Metric.mem_ball, dist_eq_norm] at hu
    have htri : ‖u - x‖ ≤ ‖u - gridRound δ x‖ + ‖x - gridRound δ x‖ := by
      rw [← norm_sub_rev (gridRound δ x) x]
      simpa [sub_add_sub_cancel] using norm_add_le (u - gridRound δ x) (gridRound δ x - x)
    exact ⟨x, P₁.coe_toFinset ▸ Finset.mem_coe.mpr hxP₁, u - x, by
      rw [Metric.mem_ball, dist_zero_right]
      linarith [(norm_sub_gridRound_le hδ x).trans herr], add_sub_cancel x u⟩
  obtain ⟨S_tr, hStr_card, hStr_cov⟩ := exists_translates_cover_dilate_two P₁
  have hZZ_grid : ∀ u ∈ Z + Z, isGridPoint δ u := fun u hu ↦ by
    obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Finset.mem_add.mp hu
    exact isGridPoint_add (hZ_grid z₁ hz₁) (hZ_grid z₂ hz₂)
  have hZZ_sub : Z + Z ⊆ (S_tr ×ˢ Z).biUnion fun p ↦
      (Z + Z).filter fun u ↦ dist u (p.1 + p.2) ≤ 3 / 8 := by
    intro u hu
    obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Finset.mem_add.mp hu
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hz₁
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hz₂
    have hx12 : x₁ + x₂ ∈ (P₁.dilate 2).toFinset := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, ← P₁.dilate_toFinset_add_dilate_toFinset 1 1,
        P₁.dilate_one]
      exact Finset.mem_add.mpr ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    obtain ⟨t, htS, x, hxP₁, htx⟩ := Finset.mem_add.mp (hStr_cov hx12)
    refine Finset.mem_biUnion.mpr ⟨(t, gridRound δ x),
      Finset.mem_product.mpr ⟨htS, Finset.mem_image_of_mem _ hxP₁⟩, Finset.mem_filter.mpr ⟨hu, ?_⟩⟩
    rw [dist_eq_norm]
    have heq : gridRound δ x₁ + gridRound δ x₂ - (t + gridRound δ x) =
        (gridRound δ x₁ - x₁) + (gridRound δ x₂ - x₂) + (x - gridRound δ x) := by
      rw [eq_sub_of_add_eq htx]; abel
    rw [heq]
    have e1 := norm_sub_rev x₁ (gridRound δ x₁) ▸ (norm_sub_gridRound_le hδ x₁).trans herr
    have e2 := norm_sub_rev x₂ (gridRound δ x₂) ▸ (norm_sub_gridRound_le hδ x₂).trans herr
    have e3 := (norm_sub_gridRound_le hδ x).trans herr
    linarith [norm_add_le ((gridRound δ x₁ - x₁) + (gridRound δ x₂ - x₂)) (x - gridRound δ x),
      norm_add_le (gridRound δ x₁ - x₁) (gridRound δ x₂ - x₂)]
  have hZZ_doub : (#(Z + Z) : ℝ) ≤ K * (#Z : ℝ) := by
    have hcard_le : (#(Z + Z) : ℝ) ≤
        ∑ p ∈ S_tr ×ˢ Z, (#((Z + Z).filter fun u ↦ dist u (p.1 + p.2) ≤ 3 / 8) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hZZ_sub).trans Finset.card_biUnion_le
    have hterm : ∀ p ∈ S_tr ×ˢ Z,
        (#((Z + Z).filter fun u ↦ dist u (p.1 + p.2) ≤ 3 / 8) : ℝ) ≤
          (3 / (4 * δ) + 1) ^ d := fun p _ ↦ by
      have hbd := card_le_of_separated_subset_closedBall hδ (by norm_num : (0 : ℝ) ≤ 3 / 8)
        (fun u₁ hu₁ u₂ hu₂ hne ↦ dist_ge_of_isGridPoint hδ
          (hZZ_grid u₁ (Finset.mem_filter.mp hu₁).1)
          (hZZ_grid u₂ (Finset.mem_filter.mp hu₂).1) hne)
        (y := p.1 + p.2) (fun u hu ↦ (Finset.mem_filter.mp hu).2)
      rwa [show 2 * (3 / 8 : ℝ) / δ + 1 = 3 / (4 * δ) + 1 by ring] at hbd
    have hStr_r : (#S_tr : ℝ) ≤ (3 : ℝ) ^ r := by
      exact_mod_cast hStr_card.trans (Nat.pow_le_pow_right (by norm_num) hP₁_dim)
    calc (#(Z + Z) : ℝ)
        ≤ ∑ _p ∈ S_tr ×ˢ Z, (3 / (4 * δ) + 1) ^ d := hcard_le.trans (Finset.sum_le_sum hterm)
      _ = ((#S_tr : ℝ) * (#Z : ℝ)) * (3 / (4 * δ) + 1) ^ d := by
          simp [Finset.card_product, Nat.cast_mul]
      _ ≤ ((3 : ℝ) ^ r * (#Z : ℝ)) * (3 / (4 * δ) + 1) ^ d := by gcongr
      _ = K * (#Z : ℝ) := by simp only [K]; ring
  obtain ⟨P₂, hP₂_dim, hP₂_prop, hZZ_P₂, _, hP₂_card⟩ :=
    Finset.exists_proper_centeredProgression_of_doubling ⟨0, h0Z⟩ hZZ_doub
  refine ⟨P₂, hP₂_dim, hP₂_prop, fun x hx ↦
    ⟨gridRound δ x,
      hZZ_P₂ (Finset.mem_sub.mpr ⟨_, Finset.mem_image_of_mem _ hx, 0, h0Z, sub_zero _⟩),
      ((norm_sub_gridRound_le hδ x).trans herr).trans (by norm_num)⟩, ?_⟩
  have hZ_le := (le_div_iff₀ hvball_pos).mpr hZ_vol
  calc (#P₂.toFinset : ℝ) ≤ AddCommGroup.freimanCenteredVolBound K * (#Z : ℝ) := hP₂_card
    _ ≤ AddCommGroup.freimanCenteredVolBound K *
          (volume.real (P₁.toSet + Metric.ball (0 : E) (1 / 4)) / vball) :=
        mul_le_mul_of_nonneg_left hZ_le (AddCommGroup.freimanCenteredVolBound_pos K).le
    _ = C * volume.real (P₁.toSet + Metric.ball (0 : E) (1 / 4)) := by simp only [C]; ring

private theorem iterSum_approx_of_approx {d : ℕ} [DecidableEq (EuclideanSpace ℝ (Fin d))]
    {A B : Finset (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    (hAB : ∀ a ∈ A, ∃ b ∈ B, ‖a - b‖ ≤ ε) :
    ∀ k : ℕ, ∀ u ∈ Finset.iterSum k A, ∃ v ∈ Finset.iterSum k B, ‖u - v‖ ≤ (k : ℝ) * ε
  | 0, u, hu => by
    simp only [Finset.iterSum_zero, Finset.mem_singleton] at hu
    exact ⟨0, by simp, by simp [hu]⟩
  | k + 1, u, hu => by
    obtain ⟨u₁, hu₁, a, ha, rfl⟩ := Finset.mem_add.mp hu
    obtain ⟨v₁, hv₁, hv₁_err⟩ := iterSum_approx_of_approx hAB k u₁ hu₁
    obtain ⟨b, hb, hb_err⟩ := hAB a ha
    refine ⟨v₁ + b, Finset.mem_add.mpr ⟨v₁, hv₁, b, hb, rfl⟩, ?_⟩
    rw [show (u₁ + a) - (v₁ + b) = (u₁ - v₁) + (a - b) by abel, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    exact (norm_add_le _ _).trans (add_le_add hv₁_err hb_err)

private theorem exists_dyadic_doubling {J : ℕ} (hJ : 1 ≤ J) {a : ℕ → ℝ}
    (ha0 : 1 ≤ a 0) {K : ℝ} (hK : 0 < K) (haJ : a J ≤ K ^ J) :
    ∃ j < J, a (j + 1) ≤ K * a j := by
  by_contra hnone; push Not at hnone
  have hgrow : ∀ t ≤ J, K ^ t ≤ a t ∧ (1 ≤ t → K ^ t < a t) := fun t ↦ by
    induction t with
    | zero => intro _; exact ⟨by simpa using ha0, fun h ↦ by omega⟩
    | succ t ih =>
      intro ht
      have hlt : K ^ (t + 1) < a (t + 1) := by
        rw [pow_succ']
        exact (mul_le_mul_of_nonneg_left (ih (by omega)).1 hK.le).trans_lt (hnone t (by omega))
      exact ⟨hlt.le, fun _ ↦ hlt⟩
  exact not_lt_of_ge haJ ((hgrow J le_rfl).2 hJ)

/-- **Continuous long-range inverse Freiman theorem in $\mathbb{R}^d$**: if $X \subset \mathbb{R}^d$
is a symmetric finite set containing $0$ and every $1$-separated subset of $LX$ has cardinality
at most $M \in [1, L^D]$ (with $L \ge 16$), then $X$ lies in the closed $1$-neighborhood of a
proper symmetric GAP $P$ of rank at most $R(d, D)$ and size at most $\max(C(d, D) M / L, 1)$. -/
theorem exists_long_range_proper_gap {d : ℕ} (hd : 1 ≤ d) {D : ℕ} (hD : 1 ≤ D) :
    ∃ (R : ℕ) (C : ℝ), 0 < C ∧
      ∀ [DecidableEq (EuclideanSpace ℝ (Fin d))] {X : Finset (EuclideanSpace ℝ (Fin d))},
        (0 : EuclideanSpace ℝ (Fin d)) ∈ X → (∀ x ∈ X, -x ∈ X) →
        ∀ {L : ℕ}, 16 ≤ L → ∀ {M : ℝ}, 1 ≤ M → M ≤ (L : ℝ) ^ D →
        (∀ Y : Finset (EuclideanSpace ℝ (Fin d)),
          (∀ y ∈ Y, y ∈ Finset.iterSum L X) →
          (∀ y₁ ∈ Y, ∀ y₂ ∈ Y, y₁ ≠ y₂ → 1 ≤ ‖y₁ - y₂‖) →
          (#Y : ℝ) ≤ M) →
        ∃ (r : ℕ) (P : SymmGAP (EuclideanSpace ℝ (Fin d)) r),
          r ≤ R ∧ P.IsProper ∧
          (∀ x ∈ X, ∃ y ∈ P.image, ‖x - y‖ ≤ 1) ∧
          (P.size : ℝ) ≤ max (C * M / (L : ℝ)) 1 := by
  have := isAddTorsionFree_euclideanSpace d
  let E := EuclideanSpace ℝ (Fin d)
  let D_eff : ℕ := (81 * d * d + d + 1) * D
  let K₀ : ℝ := (4 : ℝ) ^ D_eff
  have hK₀_pos : 0 < K₀ := by positivity
  let r₀ : ℕ := AddCommGroup.freimanDimBound K₀
  let F₀ : ℝ := (3 : ℝ) ^ r₀ *
    (AddCommGroup.CenteredProgression.kProperCompressionBound 2 r₀ : ℝ) *
    AddCommGroup.freimanCenteredVolBound K₀
  have hF₀_pos : 0 < F₀ := by
    have h1 : (0 : ℝ) < (AddCommGroup.CenteredProgression.kProperCompressionBound 2 r₀ : ℝ) := by
      exact_mod_cast AddCommGroup.CenteredProgression.one_le_kProperCompressionBound 2 r₀
    have h2 := AddCommGroup.freimanCenteredVolBound_pos K₀
    positivity
  obtain ⟨R, C_coarse, hC_coarse_pos, hcoarse⟩ := exists_coarsened_proper_gap hd r₀
  let v3 : ℝ := volume.real (Metric.ball (0 : E) 3)
  have hv3_pos : 0 < v3 := volume_real_ball_pos 0 (by norm_num)
  let C : ℝ := C_coarse * (8 * (20 : ℝ) ^ d * F₀ * v3)
  refine ⟨R, C, by positivity, ?_⟩
  intro _ X h0X hsymmX L hL M _hM1 hML hpack
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt d :=
    Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < d))
  have hsqrt_le : Real.sqrt d ≤ (d : ℝ) := by
    calc Real.sqrt d ≤ Real.sqrt ((d : ℝ) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [show (1 : ℝ) ≤ d from by exact_mod_cast hd])
      _ = (d : ℝ) := Real.sqrt_sq (Nat.cast_nonneg d)
  let δ : ℝ := 1 / (20 * Real.sqrt d * (L : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have herr_eq : Real.sqrt d * δ / 2 = 1 / (40 * (L : ℝ)) := by simp only [δ]; field_simp; ring
  let Xtilde : Finset E := X.image (gridRound δ) ∪ X.image (fun x ↦ -gridRound δ x)
  have h0Xt : (0 : E) ∈ Xtilde := Finset.mem_union_left _
    (gridRound_zero (d := d) δ ▸ Finset.mem_image_of_mem _ h0X)
  have hsymmXt : ∀ x ∈ Xtilde, -x ∈ Xtilde := fun x hx ↦ by
    rcases Finset.mem_union.mp hx with h1 | h2
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ ha)
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h2
      rw [neg_neg]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha)
  have hXt_grid : ∀ u ∈ Xtilde, isGridPoint δ u := fun u hu ↦ by
    rcases Finset.mem_union.mp hu with h1 | h2
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1; exact isGridPoint_gridRound δ a
    · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h2
      exact isGridPoint_neg (isGridPoint_gridRound δ a)
  have hXt_approx : ∀ u ∈ Xtilde, ∃ x ∈ X, ‖u - x‖ ≤ 1 / (40 * (L : ℝ)) := fun u hu ↦ by
    rcases Finset.mem_union.mp hu with h1 | h2
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h1
      exact ⟨a, ha, by rw [norm_sub_rev, ← herr_eq]; exact norm_sub_gridRound_le hδ_pos a⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h2
      exact ⟨-a, hsymmX a ha, by
        rw [sub_neg_eq_add, add_comm, ← sub_eq_add_neg, ← herr_eq]
        exact norm_sub_gridRound_le hδ_pos a⟩
  obtain ⟨S, hSLX, hSsep, hScov⟩ := exists_maximal_separated (Finset.iterSum L X) zero_lt_one
  have hS_card : (#S : ℝ) ≤ M := hpack S (fun _ hy ↦ hSLX hy) fun y₁ hy₁ y₂ hy₂ hne ↦ by
    rw [← dist_eq_norm]; exact hSsep y₁ hy₁ y₂ hy₂ hne
  have hLXt_near_S : ∀ u ∈ Finset.iterSum L Xtilde, ∃ s ∈ S, dist u s ≤ 2 := fun u hu ↦ by
    obtain ⟨v, hv, huv⟩ := iterSum_approx_of_approx hXt_approx L u hu
    obtain ⟨s, hsS, hvs⟩ := hScov v hv
    have huv' : dist u v ≤ 1 / 40 := by
      rw [dist_eq_norm]; exact huv.trans_eq (by field_simp)
    exact ⟨s, hsS, by linarith [dist_triangle u v s]⟩
  have hLXt_card : (#(Finset.iterSum L Xtilde) : ℝ) ≤ (L : ℝ) ^ D_eff := by
    have hsub : Finset.iterSum L Xtilde ⊆ S.biUnion fun s ↦
        (Finset.iterSum L Xtilde).filter fun u ↦ dist u s ≤ 2 := fun u hu ↦ by
      obtain ⟨s, hsS, hus⟩ := hLXt_near_S u hu
      exact Finset.mem_biUnion.mpr ⟨s, hsS, Finset.mem_filter.mpr ⟨hu, hus⟩⟩
    have hcard_sum : (#(Finset.iterSum L Xtilde) : ℝ) ≤
        ∑ s ∈ S, (#((Finset.iterSum L Xtilde).filter fun u ↦ dist u s ≤ 2) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have hterm : ∀ s ∈ S, (#((Finset.iterSum L Xtilde).filter fun u ↦ dist u s ≤ 2) : ℝ) ≤
        (81 * (d : ℝ) * (L : ℝ)) ^ d := fun s _ ↦ by
      have hbd := card_le_of_separated_subset_closedBall hδ_pos (by norm_num : (0 : ℝ) ≤ 2)
        (fun u₁ hu₁ u₂ hu₂ hne ↦ dist_ge_of_isGridPoint hδ_pos
          (isGridPoint_iterSum hXt_grid L u₁ (Finset.mem_filter.mp hu₁).1)
          (isGridPoint_iterSum hXt_grid L u₂ (Finset.mem_filter.mp hu₂).1) hne)
        (y := s) (fun u hu ↦ (Finset.mem_filter.mp hu).2)
      have harg : 2 * (2 : ℝ) / δ + 1 ≤ 81 * (d : ℝ) * (L : ℝ) := by
        rw [show 2 * (2 : ℝ) / δ = 80 * Real.sqrt d * (L : ℝ) by simp only [δ]; field_simp; ring]
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
        have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        nlinarith
      exact hbd.trans (pow_le_pow_left₀ (by positivity) harg d)
    have h81d : (81 * (d : ℝ)) ^ d ≤ (L : ℝ) ^ (81 * d * d) := by
      have h2L : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 2 ≤ L)
      have hbase : 81 * (d : ℝ) ≤ (L : ℝ) ^ (81 * d) := by
        calc 81 * (d : ℝ) = ((81 * d : ℕ) : ℝ) := by push_cast; rfl
          _ ≤ ((2 ^ (81 * d) : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_two_pow_self (n := 81 * d)).le
          _ ≤ (L : ℝ) ^ (81 * d) := by push_cast; exact pow_le_pow_left₀ (by norm_num) h2L _
      exact (pow_le_pow_left₀ (by positivity) hbase d).trans_eq (pow_mul _ _ _).symm
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
    have hexp_le : D + (81 * d * d + d) ≤ D_eff := by
      have hmul : 81 * d * d + d ≤ (81 * d * d + d) * D := Nat.le_mul_of_pos_right _ hD
      dsimp only [D_eff]
      nlinarith
    calc (#(Finset.iterSum L Xtilde) : ℝ)
        ≤ (#S : ℝ) * (81 * (d : ℝ) * (L : ℝ)) ^ d :=
          hcard_sum.trans ((Finset.sum_le_sum hterm).trans (by simp))
      _ ≤ M * (81 * (d : ℝ) * (L : ℝ)) ^ d := mul_le_mul_of_nonneg_right hS_card (by positivity)
      _ ≤ (L : ℝ) ^ D * ((81 * (d : ℝ)) ^ d * (L : ℝ) ^ d) := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_right hML (by positivity)
      _ ≤ (L : ℝ) ^ D * ((L : ℝ) ^ (81 * d * d) * (L : ℝ) ^ d) := by gcongr
      _ = (L : ℝ) ^ (D + (81 * d * d + d)) := by simp only [pow_add]
      _ ≤ (L : ℝ) ^ D_eff := pow_le_pow_right₀ hL1 hexp_le
  let J : ℕ := Nat.log 2 L
  have hJ_ge4 : 4 ≤ J := Nat.le_log_of_pow_le (by norm_num) (by omega : 2 ^ 4 ≤ L)
  have h2J_le : 2 ^ J ≤ L := Nat.pow_log_le_self 2 (by omega)
  have hL_lt : L < 2 ^ (J + 1) := Nat.lt_pow_succ_log_self (by norm_num) L
  let a_seq : ℕ → ℝ := fun t ↦ (#(Finset.iterSum (2 ^ t) Xtilde) : ℝ)
  have ha0 : 1 ≤ a_seq 0 := by
    dsimp only [a_seq]
    exact_mod_cast Finset.card_pos.mpr ⟨0, Finset.zero_mem_iterSum h0Xt _⟩
  have haJ : a_seq J ≤ K₀ ^ J := by
    have haJ_le : a_seq J ≤ (L : ℝ) ^ D_eff :=
      (show a_seq J ≤ (#(Finset.iterSum L Xtilde) : ℝ) from by
        dsimp only [a_seq]
        exact_mod_cast Finset.card_le_card (Finset.iterSum_mono_of_zero_mem h0Xt h2J_le)).trans
        hLXt_card
    have hL_le_4J : (L : ℝ) ≤ (4 : ℝ) ^ J := by
      have h1 : (L : ℝ) ≤ (2 : ℝ) ^ (2 * J) := by
        exact_mod_cast hL_lt.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      calc (L : ℝ) ≤ ((2 : ℝ) ^ 2) ^ J := by rwa [← pow_mul]
        _ = (4 : ℝ) ^ J := by norm_num
    calc a_seq J ≤ ((4 : ℝ) ^ J) ^ D_eff := haJ_le.trans (pow_le_pow_left₀ hL_pos.le hL_le_4J D_eff)
      _ = K₀ ^ J := by simp only [K₀, ← pow_mul, mul_comm J D_eff]
  obtain ⟨j, hjJ, hdoub_j⟩ := exists_dyadic_doubling (by omega : 1 ≤ J) ha0 hK₀_pos haJ
  let Ytilde : Finset E := Finset.iterSum (2 ^ j) Xtilde
  have h0Yt : (0 : E) ∈ Ytilde := Finset.zero_mem_iterSum h0Xt (2 ^ j)
  have hsymmYt : ∀ y ∈ Ytilde, -y ∈ Ytilde := fun _ hy ↦ Finset.neg_mem_iterSum_of_symm hsymmXt hy
  have hYt_doub : (#(Ytilde + Ytilde) : ℝ) ≤ K₀ * (#Ytilde : ℝ) := by
    have h2j : Finset.iterSum (2 ^ (j + 1)) Xtilde = Ytilde + Ytilde := by
      rw [pow_succ, mul_two, Finset.iterSum_add]
    simpa only [a_seq, h2j] using hdoub_j
  have hzero_case : (∀ u ∈ Xtilde, ‖u‖ ≤ 1 / 2) →
      ∃ (r : ℕ) (P : SymmGAP E r), r ≤ R ∧ P.IsProper ∧
        (∀ x ∈ X, ∃ y ∈ P.image, ‖x - y‖ ≤ 1) ∧ (P.size : ℝ) ≤ max (C * M / (L : ℝ)) 1 :=
    fun hsmall ↦ ⟨0, SymmGAP.zero E, Nat.zero_le R, SymmGAP.isProper_zero, fun x hx ↦
      ⟨0, by simp [SymmGAP.image_zero], by
        have h1 : ‖x - gridRound δ x‖ ≤ 1 / (40 * (L : ℝ)) :=
          herr_eq ▸ norm_sub_gridRound_le hδ_pos x
        have h2 := hsmall _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))
        have h40 : 1 / (40 * (L : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
          linarith
        have htri : ‖x - 0‖ ≤ ‖x - gridRound δ x‖ + ‖gridRound δ x‖ := by
          simpa using norm_add_le (x - gridRound δ x) (gridRound δ x)
        linarith⟩, by simp [SymmGAP.size_zero]⟩
  by_cases hYt_small : ∀ y ∈ Ytilde, ‖y‖ < 1 / 2
  · exact hzero_case fun u hu ↦
      (hYt_small u (Finset.subset_iterSum_of_le h0Xt Nat.one_le_two_pow hu)).le
  push Not at hYt_small
  let m : ℕ := L / 2 ^ j
  have h2j_pos : 0 < 2 ^ j := Nat.two_pow_pos j
  have h2j1_le : 2 ^ (j + 1) ≤ L := (Nat.pow_le_pow_right (by norm_num) hjJ).trans h2J_le
  have hm_ge1 : 1 ≤ m := (Nat.le_div_iff_mul_le h2j_pos).mpr
    (by simpa using (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)).trans h2j1_le)
  have hL_le_2m : (L : ℝ) ≤ 2 * (m : ℝ) * (2 ^ j : ℝ) := by
    have hlt : L < (m + 1) * 2 ^ j := by
      simpa only [m, add_mul, one_mul] using Nat.lt_div_mul_add (a := L) h2j_pos
    exact_mod_cast hlt.le.trans (Nat.mul_le_mul_right (2 ^ j) (by omega : m + 1 ≤ 2 * m))
  have hYt_vol_grow := volume_iterSum_add_ball_ge h0Yt hsymmYt (by norm_num : (0 : ℝ) < 1 / 2)
    hYt_small hm_ge1
  have hmYt_sub : (Finset.iterSum m Ytilde : Set E) + Metric.ball 0 (1 / 4) ⊆
      ⋃ s ∈ S, Metric.ball s 3 := by
    rintro _ ⟨u, hu, b, hb, rfl⟩
    have huL : u ∈ Finset.iterSum L Xtilde :=
      Finset.iterSum_mono_of_zero_mem h0Xt (Nat.div_mul_le_self L (2 ^ j))
        (Finset.iterSum_mul m (2 ^ j) Xtilde ▸ Finset.mem_coe.mp hu)
    obtain ⟨s, hsS, hus⟩ := hLXt_near_S u huL
    rw [Metric.mem_ball, dist_zero_right] at hb
    refine Set.mem_biUnion hsS ?_
    rw [Metric.mem_ball, dist_eq_norm, show u + b - s = (u - s) + b by abel]
    linarith [norm_add_le (u - s) b, dist_eq_norm u s]
  have hmYt_vol :
      volume.real ((Finset.iterSum m Ytilde : Set E) + Metric.ball 0 (1 / 4)) ≤ M * v3 := by
    have hfin : volume (⋃ s ∈ S, Metric.ball s 3) ≠ ⊤ :=
      ((measure_biUnion_finset_le S _).trans_lt
        (ENNReal.sum_lt_top.mpr fun _ _ ↦ measure_ball_lt_top)).ne
    calc volume.real ((Finset.iterSum m Ytilde : Set E) + Metric.ball 0 (1 / 4))
        ≤ ∑ s ∈ S, volume.real (Metric.ball s 3) :=
          (measureReal_mono hmYt_sub hfin).trans (measureReal_biUnion_finset_le S _)
      _ = (#S : ℝ) * v3 := by
          simp only [Measure.real, Measure.addHaar_ball_center, Finset.sum_const, nsmul_eq_mul, v3]
      _ ≤ M * v3 := mul_le_mul_of_nonneg_right hS_card hv3_pos.le
  have hYt_vol_ub : volume.real ((Ytilde : Set E) + Metric.ball 0 (1 / 4)) ≤
      4 * v3 * ((2 ^ j : ℝ) * M / (L : ℝ)) := by
    rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at hYt_vol_grow
    have h1 := hYt_vol_grow.trans hmYt_vol
    have hLm : (L : ℝ) / (4 * (2 ^ j : ℝ)) ≤ (m : ℝ) / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have h2 := (mul_le_mul_of_nonneg_right hLm measureReal_nonneg).trans h1
    have h2j_rpos : (0 : ℝ) < (2 ^ j : ℝ) := by positivity
    rw [show 4 * v3 * ((2 ^ j : ℝ) * M / (L : ℝ)) = 4 * (2 ^ j : ℝ) * (M * v3) / (L : ℝ) by ring,
      le_div_iff₀ hL_pos]
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 4 * (2 ^ j : ℝ))
    have h4 : 4 * (2 ^ j : ℝ) *
        ((L : ℝ) / (4 * (2 ^ j : ℝ)) * volume.real ((Ytilde : Set E) + Metric.ball 0 (1 / 4))) =
        volume.real ((Ytilde : Set E) + Metric.ball 0 (1 / 4)) * (L : ℝ) := by
      field_simp
    linarith
  obtain ⟨Q₀, hQ₀_dim, hQ₀_prop, hYtYt_Q₀, _, hQ₀_card⟩ :=
    Finset.exists_proper_centeredProgression_of_doubling ⟨0, h0Yt⟩ hYt_doub
  have hYt_Q₀ : Ytilde ⊆ Q₀.toFinset := fun y hy ↦
    hYtYt_Q₀ (Finset.mem_sub.mpr ⟨y, hy, 0, h0Yt, sub_zero y⟩)
  obtain ⟨Q, hQ₀_Q, hQ_2prop, hQ_dim, hQ_vol⟩ :=
    AddCommGroup.CenteredProgression.exists_isKProper_subset_le_dim (s := 2) (by norm_num) Q₀
  have hYt_Q : Ytilde ⊆ Q.toFinset := hYt_Q₀.trans hQ₀_Q
  have hQ_dim_r₀ : Q.dim ≤ r₀ := hQ_dim.trans hQ₀_dim
  have hQ3_card : (#(Q.dilate 3).toFinset : ℝ) ≤ F₀ * (#Ytilde : ℝ) := by
    have hnat : #(Q.dilate 3).toFinset ≤
        3 ^ r₀ * AddCommGroup.CenteredProgression.kProperCompressionBound 2 r₀ * Q₀.volume := by
      calc #(Q.dilate 3).toFinset ≤ 3 ^ Q.dim * Q.volume :=
            (Q.dilate 3).card_toFinset_le_volume.trans (Q.dilate_volume_le (by norm_num))
        _ ≤ 3 ^ r₀ * (AddCommGroup.CenteredProgression.kProperCompressionBound 2 Q₀.dim *
              Q₀.volume) := Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hQ_dim_r₀) hQ_vol
        _ ≤ 3 ^ r₀ * (AddCommGroup.CenteredProgression.kProperCompressionBound 2 r₀ *
              Q₀.volume) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
                (AddCommGroup.CenteredProgression.kProperCompressionBound_mono 2 hQ₀_dim))
        _ = 3 ^ r₀ * AddCommGroup.CenteredProgression.kProperCompressionBound 2 r₀ *
              Q₀.volume := by ring
    have h4 : (#(Q.dilate 3).toFinset : ℝ) ≤
        (3 : ℝ) ^ r₀ * (AddCommGroup.CenteredProgression.kProperCompressionBound 2 r₀ : ℝ) *
          (#Q₀.toFinset : ℝ) := by
      rw [hQ₀_prop.card_toFinset_eq_volume]; exact_mod_cast hnat
    calc (#(Q.dilate 3).toFinset : ℝ)
        ≤ (3 : ℝ) ^ r₀ * (AddCommGroup.CenteredProgression.kProperCompressionBound 2 r₀ : ℝ) *
            (AddCommGroup.freimanCenteredVolBound K₀ * (#Ytilde : ℝ)) :=
          h4.trans (by gcongr)
      _ = F₀ * (#Ytilde : ℝ) := by simp only [F₀]; ring
  have hQ_vol_ub := volume_gap_le_of_subset_homogeneity Q hYt_Q hF₀_pos hQ3_card
  let P₁ := Q.shrinkDiv (2 ^ j)
  have hXt_P₁ : Xtilde ⊆ P₁.toFinset := fun a ha ↦
    AddCommGroup.CenteredProgression.mem_shrinkDiv_toFinset_of_isKProper_two hQ_2prop
      Nat.one_le_two_pow fun k _ hk ↦
        hYt_Q (Finset.iterSum_mono_of_zero_mem h0Xt hk (Finset.nsmul_mem_iterSum ha k))
  by_cases hP₁_small : ∀ x ∈ P₁.toFinset, ‖x‖ < 1 / 2
  · exact hzero_case fun u hu ↦ (hP₁_small u (hXt_P₁ hu)).le
  push Not at hP₁_small
  have hP₁_symm : ∀ x ∈ P₁.toFinset, -x ∈ P₁.toFinset := fun x hx ↦ by
    obtain ⟨ℓ, hℓ, rfl⟩ := AddCommGroup.CenteredProgression.mem_toFinset.mp hx
    exact AddCommGroup.CenteredProgression.mem_toFinset.mpr
      ⟨-ℓ, fun i ↦ by simpa using hℓ i, P₁.eval_neg ℓ⟩
  have hP₁_grow := volume_iterSum_add_ball_ge P₁.zero_mem_toFinset hP₁_symm
    (by norm_num : (0 : ℝ) < 1 / 2) hP₁_small (Nat.one_le_two_pow (n := j))
  rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num] at hP₁_grow
  have hP₁_sub_Q : (Finset.iterSum (2 ^ j) P₁.toFinset : Set E) + Metric.ball 0 (1 / 4) ⊆
      Q.toSet + Metric.ball 0 (1 / 2) := by
    rintro _ ⟨u, hu, b, hb, rfl⟩
    exact ⟨u, Q.coe_toFinset ▸ Finset.mem_coe.mpr
      (AddCommGroup.CenteredProgression.iterSum_shrinkDiv_subset Q (2 ^ j) (Finset.mem_coe.mp hu)),
      b, Metric.ball_subset_ball (by norm_num) hb, rfl⟩
  have hP₁_vol_ub : volume.real (P₁.toSet + Metric.ball (0 : E) (1 / 4)) ≤
      (8 * (20 : ℝ) ^ d * F₀ * v3) * M / (L : ℝ) := by
    have hchain : ((2 ^ j : ℝ) / 2) * volume.real (P₁.toSet + Metric.ball (0 : E) (1 / 4)) ≤
        ((2 ^ j : ℝ) / 2) * ((8 * (20 : ℝ) ^ d * F₀ * v3) * M / (L : ℝ)) := by
      rw [← P₁.coe_toFinset]
      calc ((2 ^ j : ℝ) / 2) * volume.real ((P₁.toFinset : Set E) + Metric.ball 0 (1 / 4))
          ≤ volume.real ((Finset.iterSum (2 ^ j) P₁.toFinset : Set E) + Metric.ball 0 (1 / 4)) := by
            simpa [Nat.cast_pow] using hP₁_grow
        _ ≤ volume.real (Q.toSet + Metric.ball 0 (1 / 2)) :=
            measureReal_mono hP₁_sub_Q (Q.coe_toFinset ▸ volume_finset_add_ball_ne_top Q.toFinset _)
        _ ≤ (20 : ℝ) ^ d * F₀ * volume.real ((Ytilde : Set E) + Metric.ball 0 (1 / 4)) := hQ_vol_ub
        _ ≤ (20 : ℝ) ^ d * F₀ * (4 * v3 * ((2 ^ j : ℝ) * M / (L : ℝ))) :=
            mul_le_mul_of_nonneg_left hYt_vol_ub (by positivity)
        _ = ((2 ^ j : ℝ) / 2) * ((8 * (20 : ℝ) ^ d * F₀ * v3) * M / (L : ℝ)) := by ring
    exact le_of_mul_le_mul_left hchain (by positivity)
  obtain ⟨P₂, hP₂_dim, hP₂_prop, hP₁_near_P₂, hP₂_card⟩ :=
    hcoarse P₁ (by simpa [P₁] using hQ_dim_r₀)
  refine ⟨P₂.dim, P₂.toSymmGAP, hP₂_dim,
    (AddCommGroup.CenteredProgression.toSymmGAP_isProper_iff P₂).mpr hP₂_prop, fun x hx ↦ ?_, ?_⟩
  · obtain ⟨y, hyP₂, huy⟩ := hP₁_near_P₂ (gridRound δ x)
      (hXt_P₁ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx)))
    refine ⟨y, by
      rw [AddCommGroup.CenteredProgression.toSymmGAP_image, ← P₂.coe_toFinset]
      exact Finset.mem_coe.mpr hyP₂, ?_⟩
    have h1 : ‖x - gridRound δ x‖ ≤ 1 / (40 * (L : ℝ)) :=
      herr_eq ▸ norm_sub_gridRound_le hδ_pos x
    have h40 : 1 / (40 * (L : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
      linarith
    have htri : ‖x - y‖ ≤ ‖x - gridRound δ x‖ + ‖gridRound δ x - y‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x - gridRound δ x) (gridRound δ x - y)
    linarith
  · rw [AddCommGroup.CenteredProgression.toSymmGAP_size]
    refine le_trans ?_ (le_max_left _ _)
    calc (#P₂.toFinset : ℝ)
        ≤ C_coarse * volume.real (P₁.toSet + Metric.ball (0 : E) (1 / 4)) := hP₂_card
      _ ≤ C_coarse * ((8 * (20 : ℝ) ^ d * F₀ * v3) * M / (L : ℝ)) :=
          mul_le_mul_of_nonneg_left hP₁_vol_ub hC_coarse_pos.le
      _ = C * M / (L : ℝ) := by simp only [C]; ring

end ProbabilityTheory

end
