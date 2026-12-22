module

public import PaperLib.Dynamics.ThermodynamicFormalism.TransferOperator
public import PaperLib.Dynamics.Topological.Expansivity
public import Mathlib.Analysis.Subadditive
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import Mathlib.Dynamics.TopologicalEntropy.CoverEntropy

import PaperLib.Dynamics.TopologicalEntropy.IterateProduct

/-!
# Symbolic Word Complexity, Subshift Entropy, and Topological Markov Shifts

Bowen–Dinaburg topological entropy on one-sided and two-sided symbolic shift spaces over finite
discrete alphabets: prefix word languages and pattern-language equivalence, word-complexity
submultiplicativity and Fekete convergence of $\frac{1}{n} \log \# \mathcal{W}_n(Y)$, exact
word-complexity formulas for upper and lower Bowen–Dinaburg entropies, full-shift evaluations
$\log(\# A)$, Perron–Frobenius entropy $\log \lambda(M_R)$ for irreducible topological Markov
shifts, and exact Fibonacci complexity $F_{n+2}$ and golden-ratio entropy $\log \varphi$ for the
golden-mean subshift.

## Main declarations
- `Dynamics.oneSidedWordSet`, `Dynamics.twoSidedWordSet`, `Dynamics.oneSidedWordSetEquivLanguageOn`,
  `Dynamics.oneSidedLogWordSeq`.
- `Dynamics.ncard_oneSidedWordSet_monotone`, `Dynamics.ncard_oneSidedWordSet_add_le`,
  `Dynamics.coverEntropy_oneSidedShift_eq_expGrowthSup`,
  `Dynamics.coverEntropyInf_oneSidedShift_eq_expGrowthInf`,
  `Dynamics.expGrowthInf_oneSidedWordSet_eq_expGrowthSup`,
  `Dynamics.tendsto_oneSidedLogWordSeq_div`, `Dynamics.coverEntropy_oneSidedShift_eq_sInf`,
  `Dynamics.coverEntropy_oneSidedShift_le_log_card`, `Dynamics.coverEntropy_oneSidedShift_univ`,
  `Dynamics.coverEntropy_subshift_nat`.
- `Dynamics.ncard_twoSidedWordSet_monotone`, `Dynamics.ncard_twoSidedWordSet_add_le`,
  `Dynamics.coverEntropy_twoSidedShift_eq_expGrowthSup`,
  `Dynamics.coverEntropyInf_twoSidedShift_eq_expGrowthInf`,
  `Dynamics.expGrowthInf_twoSidedWordSet_eq_expGrowthSup`,
  `Dynamics.coverEntropy_twoSidedShift_univ`.
- `Dynamics.markovSubshift`, `Dynamics.markovAdjMatrix`, `Dynamics.goldenMeanSubshift`,
  `Dynamics.ncard_oneSidedWordSet_markovSubshift_succ`,
  `Dynamics.coverEntropy_oneSidedShift_markovSubshift`,
  `Dynamics.coverEntropy_oneSidedShift_markovSubshift_eq_spectralPressure`,
  `Dynamics.ncard_oneSidedWordSet_goldenMeanSubshift`,
  `Dynamics.coverEntropy_oneSidedShift_goldenMeanSubshift`,
  `Dynamics.coverEntropy_oneSidedShift_goldenMeanSubshift_mem_Ioo`.
-/

@[expose] public section

open ENNReal EReal ExpGrowth Filter Function Matrix Set UniformSpace
open scoped Finset SetRel Topology Uniformity

namespace Dynamics

private lemma coverEntropy_eq_of_hasBasis {X : Type*} [UniformSpace X] {T : X → X} {F : Set X}
    {ι : Type*} {p : ι → Prop} {s : ι → SetRel X X} (hb : (𝓤 X).HasBasis p s) (hp : ∃ i, p i)
    {u : ℕ → ℝ≥0∞} (hu : Monotone u) (sh : ι → ℕ)
    (hmin : ∀ i, p i → ∀ᶠ n : ℕ in atTop,
      (coverMincard T F (s i) n).toENNReal = u (n + sh i)) :
    coverEntropy T F = expGrowthSup u ∧ coverEntropyInf T F = expGrowthInf u := by
  obtain ⟨i₀, hi₀⟩ := hp
  have hsup : ∀ i, p i → coverEntropyEntourage T F (s i) = expGrowthSup u := fun i hi ↦
    (expGrowthSup_congr (hmin i hi)).trans (hu.expGrowthSup_add_const (sh i))
  have hinf : ∀ i, p i → coverEntropyInfEntourage T F (s i) = expGrowthInf u := fun i hi ↦
    (expGrowthInf_congr (hmin i hi)).trans (hu.expGrowthInf_add_const (sh i))
  refine ⟨?_, ?_⟩
  · rw [coverEntropy_eq_iSup_basis hb]
    exact le_antisymm (iSup₂_le fun i hi ↦ (hsup i hi).le) ((hsup i₀ hi₀).symm.trans_le
      (le_iSup₂ (f := fun i (_ : p i) ↦ coverEntropyEntourage T F (s i)) i₀ hi₀))
  · rw [coverEntropyInf_eq_iSup_basis hb]
    exact le_antisymm (iSup₂_le fun i hi ↦ (hinf i hi).le) ((hinf i₀ hi₀).symm.trans_le
      (le_iSup₂ (f := fun i (_ : p i) ↦ coverEntropyInfEntourage T F (s i)) i₀ hi₀))

private lemma coverMincard_eq_ncard_image_of_equiv {X W : Type*} [Finite W]
    {T : X → X} {F : Set X} {U : SetRel X X} {n : ℕ} (f : X → W)
    (hrel : ∀ x y : X, (x, y) ∈ dynEntourage T U n ↔ f x = f y) :
    coverMincard T F U n = ((f '' F).ncard : ℕ∞) := by
  classical
  cases nonempty_fintype W; apply le_antisymm
  · rcases F.eq_empty_or_nonempty with rfl | _; · simp
    choose g _ hfg using fun w : f '' F ↦ w.property
    have hs : IsDynCoverOf T F U n (Finset.univ.image g) := fun y hyF ↦
      let w : f '' F := ⟨f y, mem_image_of_mem f hyF⟩
      ⟨g w, Finset.mem_coe.mpr (Finset.mem_image_of_mem g (Finset.mem_univ w)),
        (hrel y (g w)).mpr (hfg w).symm⟩
    exact hs.coverMincard_le_card.trans ((WithTop.coe_le_coe.mpr Finset.card_image_le).trans_eq
      (WithTop.coe_inj.mpr (Finset.card_univ.trans ((Set.toFinset_card _).symm.trans
        (Set.ncard_eq_toFinset_card' _).symm))))
  · refine le_iInf₂ fun s hs ↦ WithTop.coe_le_coe.mpr ?_
    refine (Set.ncard_le_ncard (t := f '' (s : Set X)) ?_).trans
      ((Set.ncard_image_le s.finite_toSet).trans_eq (Set.ncard_coe_finset s))
    rintro _ ⟨y, hyF, rfl⟩; obtain ⟨x, hxs, hyx⟩ := hs hyF; exact ⟨x, hxs, ((hrel y x).mp hyx).symm⟩

private lemma hasBasis_pi_nat_discrete {A : Type*} [UniformSpace A] [DiscreteUniformity A] :
    (𝓤 (ℕ → A)).HasBasis (fun m : ℕ ↦ 1 ≤ m)
      (fun m ↦ {p : (ℕ → A) × (ℕ → A) | ∀ j < m, p.1 j = p.2 j}) := by
  have h1 : 𝓤 (ℕ → A) = ⨅ j : ℕ, 𝓟 {p : (ℕ → A) × (ℕ → A) | p.1 j = p.2 j} := by
    rw [Pi.uniformity]; refine iInf_congr fun _ ↦ ?_
    rw [DiscreteUniformity.eq_principal_setRelId A, comap_principal]; rfl
  rw [h1]; refine (hasBasis_iInf_principal_finite _).to_hasBasis (fun S hS ↦ ?_) (fun m _ ↦ ?_)
  · exact ⟨hS.toFinset.sup id + 1, Nat.le_add_left 1 _, fun p hp ↦ mem_iInter₂.mpr fun j hj ↦
      hp j (Nat.lt_succ_of_le (Finset.le_sup (f := id) (hS.mem_toFinset.mpr hj)))⟩
  · exact ⟨(Finset.range m : Set ℕ), Finset.finite_toSet _, fun p hp j hj ↦
      mem_iInter₂.mp hp j (Finset.mem_coe.mpr (Finset.mem_range.mpr hj))⟩

private lemma hasBasis_pi_int_discrete {A : Type*} [UniformSpace A] [DiscreteUniformity A] :
    (𝓤 (ℤ → A)).HasBasis (fun _ : ℕ ↦ True)
      (fun m : ℕ ↦ {p : (ℤ → A) × (ℤ → A) | ∀ j : ℤ, _root_.abs j ≤ (m : ℤ) → p.1 j = p.2 j}) := by
  have h1 : 𝓤 (ℤ → A) = ⨅ j : ℤ, 𝓟 {p : (ℤ → A) × (ℤ → A) | p.1 j = p.2 j} := by
    rw [Pi.uniformity]; refine iInf_congr fun _ ↦ ?_
    rw [DiscreteUniformity.eq_principal_setRelId A, comap_principal]; rfl
  rw [h1]; refine (hasBasis_iInf_principal_finite _).to_hasBasis (fun S hS ↦ ?_) (fun m _ ↦ ?_)
  · refine ⟨hS.toFinset.sup Int.natAbs, trivial, fun p hp ↦ mem_iInter₂.mpr fun j hj ↦ hp j ?_⟩
    exact Int.natCast_natAbs j ▸
      Nat.cast_le.mpr (Finset.le_sup (f := Int.natAbs) (hS.mem_toFinset.mpr hj))
  · exact ⟨(Finset.Icc (-(m : ℤ)) (m : ℤ) : Set ℤ), Finset.finite_toSet _, fun p hp j hj ↦
      mem_iInter₂.mp hp j (Finset.mem_coe.mpr (Finset.mem_Icc.mpr (abs_le.mp hj)))⟩

/-- Prefix word language $\mathcal{W}_n(Y) = \{(x_0, \dots, x_{n-1}) \mid x \in Y\}$ of length $n$
for a one-sided configuration set $Y \subseteq A^{\mathbb{N}}$. -/
def oneSidedWordSet {A : Type*} (Y : Set (ℕ → A)) (n : ℕ) : Set (Fin n → A) :=
  {w | ∃ x ∈ Y, ∀ k : Fin n, x k = w k}

/-- Definitional unfolding of `oneSidedWordSet`. -/
theorem oneSidedWordSet_def {A : Type*} (Y : Set (ℕ → A)) (n : ℕ) :
    oneSidedWordSet Y n = {w | ∃ x ∈ Y, ∀ k : Fin n, x k = w k} := rfl

/-- Membership characterization for `oneSidedWordSet Y n`. -/
@[simp, grind =] theorem mem_oneSidedWordSet_iff {A : Type*} {Y : Set (ℕ → A)} {n : ℕ}
    {w : Fin n → A} : w ∈ oneSidedWordSet Y n ↔ ∃ x ∈ Y, ∀ k : Fin n, x k = w k := Iff.rfl

/-- Prefix word language $\mathcal{W}_n(Z) = \{(x_0, \dots, x_{n-1}) \mid x \in Z\}$ of length $n$
for a two-sided configuration set $Z \subseteq A^{\mathbb{Z}}$. -/
def twoSidedWordSet {A : Type*} (Z : Set (ℤ → A)) (n : ℕ) : Set (Fin n → A) :=
  {w | ∃ x ∈ Z, ∀ k : Fin n, x (k : ℕ) = w k}

/-- Definitional unfolding of `twoSidedWordSet`. -/
theorem twoSidedWordSet_def {A : Type*} (Z : Set (ℤ → A)) (n : ℕ) :
    twoSidedWordSet Z n = {w | ∃ x ∈ Z, ∀ k : Fin n, x (k : ℕ) = w k} := rfl

/-- Membership characterization for `twoSidedWordSet Z n`. -/
@[simp, grind =] theorem mem_twoSidedWordSet_iff {A : Type*} {Z : Set (ℤ → A)} {n : ℕ}
    {w : Fin n → A} : w ∈ twoSidedWordSet Z n ↔ ∃ x ∈ Z, ∀ k : Fin n, x (k : ℕ) = w k := Iff.rfl

/-- The one-sided left shift coincides with `SymbolicDynamics.FullShift.shift (1 : ℕ)`. -/
theorem oneSidedShift_eq_fullShift (A : Type*) :
    (oneSidedShift : (ℕ → A) → (ℕ → A)) = SymbolicDynamics.FullShift.shift (1 : ℕ) := by
  ext x k; rw [oneSidedShift_apply, SymbolicDynamics.FullShift.shift_apply, add_comm]

/-- The two-sided left shift coincides with `SymbolicDynamics.FullShift.shift (1 : ℤ)`. -/
theorem coe_twoSidedShift_eq_fullShift (A : Type*) [TopologicalSpace A] :
    (⇑(twoSidedShift A) : (ℤ → A) → (ℤ → A)) = SymbolicDynamics.FullShift.shift (1 : ℤ) := by
  ext x k; rw [twoSidedShift_apply, SymbolicDynamics.FullShift.shift_apply, add_comm]

/-- Explicit bijection between `oneSidedWordSet Y n` and `LanguageOn Y (Finset.range n)`. -/
noncomputable def oneSidedWordSetEquivLanguageOn {A : Type*} [Inhabited A] (Y : Set (ℕ → A))
    (n : ℕ) : oneSidedWordSet Y n ≃ SymbolicDynamics.FullShift.LanguageOn Y (Finset.range n) where
  toFun w := ⟨{ config := fun k ↦ if hk : k < n then w.val ⟨k, hk⟩ else default
                support := Finset.range n
                condition := fun k hk ↦ dite_eq_right (Finset.mem_range.not.mp hk) }, by
    obtain ⟨x, hxY, hxw⟩ := w.property; refine ⟨x, hxY, ?_⟩
    dsimp [SymbolicDynamics.FullShift.Pattern.fromConfig]; congr 1; funext k; by_cases hk : k < n
    · rw [ite_eq_left (Finset.mem_range.mpr hk), dite_eq_left hk, hxw ⟨k, hk⟩]
    · rw [ite_eq_right (Finset.mem_range.not.mpr hk), dite_eq_right hk]⟩
  invFun p := ⟨fun k ↦ p.val.config k.val, by
    obtain ⟨x, hxY, hp⟩ := p.property; refine ⟨x, hxY, fun k ↦ ?_⟩
    have hcfg := congrFun (congrArg SymbolicDynamics.FullShift.Pattern.config hp) k.val
    dsimp [SymbolicDynamics.FullShift.Pattern.fromConfig] at hcfg
    rwa [ite_eq_left (Finset.mem_range.mpr k.isLt)] at hcfg⟩
  left_inv w := Subtype.ext (funext fun k ↦ dite_eq_left k.isLt)
  right_inv := by
    rintro ⟨⟨cfg, supp, cond⟩, x, _, hp⟩
    have hsupp := (congrArg SymbolicDynamics.FullShift.Pattern.support hp).symm; subst hsupp
    apply Subtype.ext; dsimp only; rw [SymbolicDynamics.FullShift.Pattern.mk.injEq]
    refine ⟨funext fun k ↦ ?_, rfl⟩; by_cases hk : k < n
    · exact dite_eq_left hk
    · rw [dite_eq_right hk, cond k (Finset.mem_range.not.mpr hk)]

/-- The support of the pattern `oneSidedWordSetEquivLanguageOn Y n w` is `Finset.range n`. -/
@[simp] theorem oneSidedWordSetEquivLanguageOn_apply_support {A : Type*} [Inhabited A]
    (Y : Set (ℕ → A)) (n : ℕ) (w : oneSidedWordSet Y n) :
    (oneSidedWordSetEquivLanguageOn Y n w).val.support = Finset.range n := rfl

/-- Evaluation of the configuration of `oneSidedWordSetEquivLanguageOn Y n w`. -/
@[simp] theorem oneSidedWordSetEquivLanguageOn_apply_config {A : Type*} [Inhabited A]
    (Y : Set (ℕ → A)) (n : ℕ) (w : oneSidedWordSet Y n) (k : ℕ) :
    (oneSidedWordSetEquivLanguageOn Y n w).val.config k =
      if hk : k < n then w.val ⟨k, hk⟩ else default := rfl

/-- Evaluation of the inverse equivalence `(oneSidedWordSetEquivLanguageOn Y n).symm`. -/
@[simp] theorem oneSidedWordSetEquivLanguageOn_symm_apply {A : Type*} [Inhabited A]
    (Y : Set (ℕ → A)) (n : ℕ) (p : SymbolicDynamics.FullShift.LanguageOn Y (Finset.range n))
    (k : Fin n) :
    ((oneSidedWordSetEquivLanguageOn Y n).symm p : Fin n → A) k = p.val.config k.val := rfl

/-- Positive and negative membership witnesses on a nontrivial alphabet for `oneSidedWordSet`. -/
theorem exists_mem_and_not_mem_oneSidedWordSet {A : Type*} [Nontrivial A] :
    ∃ (Y : Set (ℕ → A)) (w₁ w₂ : Fin 1 → A),
      MapsTo oneSidedShift Y Y ∧ w₁ ∈ oneSidedWordSet Y 1 ∧ w₂ ∉ oneSidedWordSet Y 1 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  exact ⟨{fun _ ↦ a}, fun _ ↦ a, fun _ ↦ b, fun x hx ↦ by rw [mem_singleton_iff.mp hx]; rfl,
    ⟨fun _ ↦ a, rfl, fun _ ↦ rfl⟩, fun ⟨x, hx, hxb⟩ ↦
      hab ((congrFun (mem_singleton_iff.mp hx) 0).symm.trans (hxb 0))⟩

/-- Positive and negative membership witnesses on a nontrivial alphabet for `twoSidedWordSet`. -/
theorem exists_mem_and_not_mem_twoSidedWordSet {A : Type*} [Nontrivial A] :
    ∃ (Z : Set (ℤ → A)) (w₁ w₂ : Fin 1 → A),
      w₁ ∈ twoSidedWordSet Z 1 ∧ w₂ ∉ twoSidedWordSet Z 1 := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  exact ⟨{fun _ ↦ a}, fun _ ↦ a, fun _ ↦ b, ⟨fun _ ↦ a, rfl, fun _ ↦ rfl⟩, fun ⟨x, hx, hxb⟩ ↦
    hab ((congrFun (mem_singleton_iff.mp hx) 0).symm.trans (hxb 0))⟩

/-- The one-sided word set of the empty configuration set is empty. -/
@[simp] theorem oneSidedWordSet_empty {A : Type*} (n : ℕ) :
    oneSidedWordSet (∅ : Set (ℕ → A)) n = ∅ := by ext w; simp

/-- The two-sided word set of the empty configuration set is empty. -/
@[simp] theorem twoSidedWordSet_empty {A : Type*} (n : ℕ) :
    twoSidedWordSet (∅ : Set (ℤ → A)) n = ∅ := by ext w; simp

/-- Over an inhabited alphabet, every word of length `n` occurs in the full one-sided shift. -/
@[simp] theorem oneSidedWordSet_univ {A : Type*} (n : ℕ) [Inhabited A] :
    oneSidedWordSet (Set.univ : Set (ℕ → A)) n = Set.univ :=
  Set.ext fun w ↦ ⟨fun _ ↦ trivial, fun _ ↦ ⟨fun k ↦ if hk : k < n then w ⟨k, hk⟩ else default,
    trivial, fun k ↦ dite_eq_left k.isLt⟩⟩

/-- For any nonempty $Y \subseteq A^{\mathbb{N}}$, the empty-word set $\mathcal{W}_0(Y)$ has
cardinality $1$. -/
theorem ncard_oneSidedWordSet_zero {A : Type*} {Y : Set (ℕ → A)} (hY : Y.Nonempty) :
    (oneSidedWordSet Y 0).ncard = 1 := by
  obtain ⟨x, hx⟩ := hY
  rw [show oneSidedWordSet Y 0 = {Fin.elim0} from Set.ext fun w ↦
    ⟨fun _ ↦ mem_singleton_iff.mpr (Subsingleton.elim w Fin.elim0),
      fun _ ↦ ⟨x, hx, fun k ↦ Fin.elim0 k⟩⟩, Set.ncard_singleton]

/-- Word-complexity monotonicity for one-sided configuration sets over a finite alphabet. -/
theorem ncard_oneSidedWordSet_monotone {A : Type*} [Finite A] (Y : Set (ℕ → A)) :
    Monotone fun n ↦ (oneSidedWordSet Y n).ncard := fun m n hmn ↦
  (Set.ncard_le_ncard (t :=
      (fun w : Fin n → A ↦ fun k : Fin m ↦ w ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩) ''
    oneSidedWordSet Y n) fun w hw ↦ by
      obtain ⟨x, hxY, hxw⟩ := mem_oneSidedWordSet_iff.mp hw
      exact ⟨fun k ↦ x k.val, ⟨x, hxY, fun _ ↦ rfl⟩, funext fun k ↦ hxw k⟩).trans
    (Set.ncard_image_le (Set.toFinite _))

private lemma injective_word_split {A : Type*} (m n : ℕ) :
    Function.Injective (fun w : Fin (m + n) → A ↦
      (fun i : Fin m ↦ w ⟨i.val, by omega⟩, fun j : Fin n ↦ w ⟨j.val + m, by omega⟩)) :=
  fun _ _ heq ↦ funext fun k ↦ by
    by_cases hk : k.val < m
    · exact congrFun (Prod.mk.inj heq).1 ⟨k.val, hk⟩
    · have hval := congrFun (Prod.mk.inj heq).2 ⟨k.val - m, by omega⟩; dsimp only at hval
      rwa [show (⟨k.val - m + m, by omega⟩ : Fin (m + n)) = k from
        Fin.ext (Nat.sub_add_cancel (not_lt.mp hk))] at hval

/-- Word-complexity submultiplicativity $\# \mathcal{W}_{m+n}(Y) \le \# \mathcal{W}_m(Y) \cdot
\# \mathcal{W}_n(Y)$ for shift-invariant $Y \subseteq A^{\mathbb{N}}$ over a finite alphabet. -/
theorem ncard_oneSidedWordSet_add_le {A : Type*} [Finite A] {Y : Set (ℕ → A)}
    (hY : MapsTo oneSidedShift Y Y) (m n : ℕ) :
    (oneSidedWordSet Y (m + n)).ncard ≤
      (oneSidedWordSet Y m).ncard * (oneSidedWordSet Y n).ncard := by
  let split := fun w : Fin (m + n) → A ↦
    (fun i : Fin m ↦ w ⟨i.val, by omega⟩, fun j : Fin n ↦ w ⟨j.val + m, by omega⟩)
  rw [← Set.ncard_image_of_injective _ (injective_word_split m n), ← Set.ncard_prod]
  refine Set.ncard_le_ncard (t := oneSidedWordSet Y m ×ˢ oneSidedWordSet Y n) ?_
  rintro _ ⟨w, hw, rfl⟩; obtain ⟨x, hxY, hxw⟩ := mem_oneSidedWordSet_iff.mp hw
  exact ⟨⟨x, hxY, fun i ↦ hxw ⟨i.val, by omega⟩⟩, ⟨oneSidedShift^[m] x, hY.iterate m hxY,
    fun j ↦ (oneSidedShift_iterate_apply m x j.val).trans (hxw ⟨j.val + m, by omega⟩)⟩⟩

/-- Real logarithmic word-complexity sequence $a_n = \log(\# \mathcal{W}_n(Y))$ for
$Y \subseteq A^{\mathbb{N}}$. -/
noncomputable def oneSidedLogWordSeq {A : Type*} (Y : Set (ℕ → A)) (n : ℕ) : ℝ :=
  Real.log ((oneSidedWordSet Y n).ncard : ℝ)

/-- Definitional unfolding of `oneSidedLogWordSeq`. -/
theorem oneSidedLogWordSeq_def {A : Type*} (Y : Set (ℕ → A)) :
    oneSidedLogWordSeq Y = fun n ↦ Real.log ((oneSidedWordSet Y n).ncard : ℝ) := rfl

/-- Evaluation of `oneSidedLogWordSeq Y n`. -/
@[simp, grind =] theorem oneSidedLogWordSeq_apply {A : Type*} (Y : Set (ℕ → A)) (n : ℕ) :
    oneSidedLogWordSeq Y n = Real.log ((oneSidedWordSet Y n).ncard : ℝ) := rfl

private lemma one_le_ncard_oneSidedWordSet {A : Type*} [Finite A] {Y : Set (ℕ → A)}
    (hY : Y.Nonempty) (n : ℕ) : 1 ≤ (oneSidedWordSet Y n).ncard :=
  (ncard_oneSidedWordSet_zero hY).symm.trans_le (ncard_oneSidedWordSet_monotone Y (Nat.zero_le n))

/-- Positivity and exponential recovery $\exp(a_n) = \# \mathcal{W}_n(Y)$ for nonempty
$Y \subseteq A^{\mathbb{N}}$ over a finite alphabet. -/
theorem oneSidedLogWordSeq_eq_log_of_nonempty {A : Type*} [Finite A] {Y : Set (ℕ → A)}
    (hY : Y.Nonempty) (n : ℕ) :
    1 ≤ (oneSidedWordSet Y n).ncard ∧
      Real.exp (oneSidedLogWordSeq Y n) = ((oneSidedWordSet Y n).ncard : ℝ) :=
  ⟨one_le_ncard_oneSidedWordSet hY n,
    Real.exp_log (Nat.cast_pos.mpr (one_le_ncard_oneSidedWordSet hY n))⟩

/-- Subadditivity of `oneSidedLogWordSeq Y` on nonempty shift-invariant $Y \subseteq A^{\mathbb{N}}$
over a finite alphabet. -/
theorem subadditive_oneSidedLogWordSeq {A : Type*} [Finite A] {Y : Set (ℕ → A)}
    (hY_ne : Y.Nonempty) (hY_inv : MapsTo oneSidedShift Y Y) :
    Subadditive (oneSidedLogWordSeq Y) := fun m n ↦ by
  have hm := Nat.cast_pos (α := ℝ).mpr (one_le_ncard_oneSidedWordSet hY_ne m)
  have hn := Nat.cast_pos (α := ℝ).mpr (one_le_ncard_oneSidedWordSet hY_ne n)
  have hmn := Nat.cast_pos (α := ℝ).mpr (one_le_ncard_oneSidedWordSet hY_ne (m + n))
  dsimp only [oneSidedLogWordSeq]; rw [← Real.log_mul hm.ne' hn.ne']
  exact Real.log_le_log hmn (by exact_mod_cast ncard_oneSidedWordSet_add_le hY_inv m n)

/-- Fekete convergence of $\frac{1}{n} \log(\# \mathcal{W}_n(Y))$ to its infimum over $n \ge 1$ for
nonempty shift-invariant $Y \subseteq A^{\mathbb{N}}$ over a finite alphabet. -/
theorem tendsto_oneSidedLogWordSeq_div {A : Type*} [Finite A] {Y : Set (ℕ → A)}
    (hY_ne : Y.Nonempty) (hY_inv : MapsTo oneSidedShift Y Y) :
    Tendsto (fun n : ℕ ↦ oneSidedLogWordSeq Y n / (n : ℝ)) atTop
      (𝓝 (sInf ((fun n : ℕ ↦ oneSidedLogWordSeq Y n / (n : ℝ)) '' Ici 1))) := by
  have hlim := (subadditive_oneSidedLogWordSeq hY_ne hY_inv).tendsto_lim
    ⟨0, by rintro _ ⟨n, rfl⟩; exact _root_.div_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr
      (one_le_ncard_oneSidedWordSet hY_ne n))) (Nat.cast_nonneg n)⟩
  rwa [Subadditive.lim] at hlim

private lemma coverEntropy_oneSidedShift_aux {A : Type*} [Finite A] [UniformSpace A]
    [DiscreteUniformity A] (Y : Set (ℕ → A)) :
    coverEntropy oneSidedShift Y = expGrowthSup (fun n ↦ ((oneSidedWordSet Y n).ncard : ℝ≥0∞)) ∧
      coverEntropyInf oneSidedShift Y =
        expGrowthInf (fun n ↦ ((oneSidedWordSet Y n).ncard : ℝ≥0∞)) := by
  refine coverEntropy_eq_of_hasBasis hasBasis_pi_nat_discrete ⟨1, le_rfl⟩
    (fun _ _ hab ↦ Nat.cast_le.mpr (ncard_oneSidedWordSet_monotone Y hab)) (· - 1) fun m hm ↦
    (eventually_ge_atTop 1).mono fun n hn ↦ ?_
  suffices coverMincard oneSidedShift Y {p : (ℕ → A) × (ℕ → A) | ∀ j < m, p.1 j = p.2 j} n =
      ((oneSidedWordSet Y (n + (m - 1))).ncard : ℕ∞) by rw [this, ENat.toENNReal_coe]
  let f : (ℕ → A) → (Fin (n + (m - 1)) → A) := fun x k ↦ x k.val
  rw [show oneSidedWordSet Y (n + (m - 1)) = f '' Y by
    ext w; simp only [mem_image, mem_oneSidedWordSet_iff, funext_iff]; rfl]
  refine coverMincard_eq_ncard_image_of_equiv f fun x y ↦ ?_
  simp only [mem_dynEntourage, mem_ofPred_eq, oneSidedShift_iterate_apply, funext_iff, f]
  refine ⟨fun h ⟨r, hr⟩ ↦ ?_, fun h k hk j hj ↦ h ⟨j + k, by omega⟩⟩
  by_cases hrm : r < m
  · simpa using h 0 (by omega) r hrm
  · simpa only [show m - 1 + (r - (m - 1)) = r by omega] using
      h (r - (m - 1)) (by omega) (m - 1) (by omega)

/-- Exact word-complexity formula for `coverEntropy oneSidedShift Y` over a finite discrete
alphabet. -/
theorem coverEntropy_oneSidedShift_eq_expGrowthSup {A : Type*} [Finite A] [UniformSpace A]
    [DiscreteUniformity A] (Y : Set (ℕ → A)) :
    coverEntropy oneSidedShift Y =
      expGrowthSup fun n ↦ ((oneSidedWordSet Y n).ncard : ℝ≥0∞) :=
  (coverEntropy_oneSidedShift_aux Y).1

/-- Exact word-complexity formula for lower Bowen–Dinaburg entropy `coverEntropyInf oneSidedShift Y`
over a finite discrete alphabet. -/
theorem coverEntropyInf_oneSidedShift_eq_expGrowthInf {A : Type*} [Finite A] [UniformSpace A]
    [DiscreteUniformity A] (Y : Set (ℕ → A)) :
    coverEntropyInf oneSidedShift Y =
      expGrowthInf fun n ↦ ((oneSidedWordSet Y n).ncard : ℝ≥0∞) :=
  (coverEntropy_oneSidedShift_aux Y).2

/-- Coincidence of lower and upper exponential word-complexity growth rates for shift-invariant
$Y \subseteq A^{\mathbb{N}}$ over a finite alphabet. -/
theorem expGrowthInf_oneSidedWordSet_eq_expGrowthSup {A : Type*} [Finite A] {Y : Set (ℕ → A)}
    (hY : MapsTo oneSidedShift Y Y) :
    expGrowthInf (fun n ↦ ((oneSidedWordSet Y n).ncard : ℝ≥0∞)) =
      expGrowthSup (fun n ↦ ((oneSidedWordSet Y n).ncard : ℝ≥0∞)) := by
  let _ : UniformSpace A := ⊥
  rw [← coverEntropyInf_oneSidedShift_eq_expGrowthInf,
    ← coverEntropy_oneSidedShift_eq_expGrowthSup]
  exact coverEntropyInf_eq_coverEntropy oneSidedShift hY

/-- For nonempty shift-invariant $Y \subseteq A^{\mathbb{N}}$ over a finite discrete alphabet,
`coverEntropy oneSidedShift Y` equals $\inf_{n \ge 1} \frac{1}{n} \log(\# \mathcal{W}_n(Y))$. -/
theorem coverEntropy_oneSidedShift_eq_sInf {A : Type*} [Finite A] [UniformSpace A]
    [DiscreteUniformity A] {Y : Set (ℕ → A)} (hY_ne : Y.Nonempty)
    (hY_inv : MapsTo oneSidedShift Y Y) :
    coverEntropy oneSidedShift Y =
      ((sInf ((fun n : ℕ ↦ oneSidedLogWordSeq Y n / (n : ℝ)) '' Ici 1) : ℝ) : EReal) := by
  rw [coverEntropy_oneSidedShift_eq_expGrowthSup]
  have htend := EReal.tendsto_coe.mpr (tendsto_oneSidedLogWordSeq_div hY_ne hY_inv)
  have hev : ∀ᶠ n : ℕ in atTop,
      ENNReal.log ((oneSidedWordSet Y n).ncard : ℝ≥0∞) / (n : EReal) =
        ((oneSidedLogWordSeq Y n / (n : ℝ) : ℝ) : EReal) :=
    (eventually_ge_atTop 1).mono fun n _ ↦ by
      rw [← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos
        (Nat.cast_pos.mpr (one_le_ncard_oneSidedWordSet hY_ne n)), EReal.coe_div]; rfl
  exact (htend.congr' (hev.mono fun _ hn ↦ hn.symm)).limsup_eq

/-- Alphabet cardinality upper bound $h_{\mathrm{top}}(\sigma, Y) \le \log(\# A)$ for any
$Y \subseteq A^{\mathbb{N}}$ over a finite discrete alphabet. -/
theorem coverEntropy_oneSidedShift_le_log_card {A : Type*} [Fintype A] [UniformSpace A]
    [DiscreteUniformity A] (Y : Set (ℕ → A)) :
    coverEntropy oneSidedShift Y ≤ ENNReal.log (Fintype.card A) := by
  rw [coverEntropy_oneSidedShift_eq_expGrowthSup, ← expGrowthSup_pow]
  refine expGrowthSup_monotone fun n ↦ ?_
  exact_mod_cast (Set.ncard_le_ncard (subset_univ (oneSidedWordSet Y n))).trans_eq
    ((Set.ncard_univ _).trans (Nat.card_eq_fintype_card.trans (by simp)))

/-- Full one-sided shift entropy $h_{\mathrm{top}}(\sigma, A^{\mathbb{N}}) = \log(\# A)$ for any
finite discrete alphabet $A$. -/
theorem coverEntropy_oneSidedShift_univ (A : Type*) [Fintype A] [UniformSpace A]
    [DiscreteUniformity A] :
    coverEntropy (oneSidedShift (A := A)) Set.univ = ENNReal.log (Fintype.card A) := by
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [show (Set.univ : Set (ℕ → A)) = ∅ from eq_empty_of_forall_notMem fun x _ ↦ hA.false (x 0),
      coverEntropy_empty, Fintype.card_eq_zero, Nat.cast_zero, ENNReal.log_zero]
  · let _ : Inhabited A := Classical.inhabited_of_nonempty hA
    rw [coverEntropy_oneSidedShift_eq_expGrowthSup, ← expGrowthSup_pow]; congr 1; ext n
    rw [oneSidedWordSet_univ, Set.ncard_univ, Nat.card_eq_fintype_card]; simp

/-- Word-complexity entropy formula for bundled subshifts over $\mathbb{N}$. -/
theorem coverEntropy_subshift_nat {A : Type*} [Finite A] [UniformSpace A] [DiscreteUniformity A]
    (S : SymbolicDynamics.FullShift.Subshift A ℕ) :
    coverEntropy oneSidedShift S.carrier =
      expGrowthSup fun n ↦ ((oneSidedWordSet S.carrier n).ncard : ℝ≥0∞) :=
  coverEntropy_oneSidedShift_eq_expGrowthSup S.carrier

/-- Word-complexity monotonicity for two-sided configuration sets over a finite alphabet. -/
theorem ncard_twoSidedWordSet_monotone {A : Type*} [Finite A] (Z : Set (ℤ → A)) :
    Monotone fun n ↦ (twoSidedWordSet Z n).ncard := fun m n hmn ↦
  (Set.ncard_le_ncard (t :=
      (fun w : Fin n → A ↦ fun k : Fin m ↦ w ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩) ''
    twoSidedWordSet Z n) fun w hw ↦ by
      obtain ⟨x, hxZ, hxw⟩ := mem_twoSidedWordSet_iff.mp hw
      exact ⟨fun k ↦ x k.val, ⟨x, hxZ, fun _ ↦ rfl⟩, funext fun k ↦ hxw k⟩).trans
    (Set.ncard_image_le (Set.toFinite _))

/-- Word-complexity submultiplicativity $\# \mathcal{W}_{m+n}(Z) \le \# \mathcal{W}_m(Z) \cdot
\# \mathcal{W}_n(Z)$ for forward-invariant $Z \subseteq A^{\mathbb{Z}}$ over a finite alphabet. -/
theorem ncard_twoSidedWordSet_add_le {A : Type*} [Finite A] [TopologicalSpace A] {Z : Set (ℤ → A)}
    (hZ : MapsTo ⇑(twoSidedShift A) Z Z) (m n : ℕ) :
    (twoSidedWordSet Z (m + n)).ncard ≤
      (twoSidedWordSet Z m).ncard * (twoSidedWordSet Z n).ncard := by
  let split := fun w : Fin (m + n) → A ↦
    (fun i : Fin m ↦ w ⟨i.val, by omega⟩, fun j : Fin n ↦ w ⟨j.val + m, by omega⟩)
  rw [← Set.ncard_image_of_injective _ (injective_word_split m n), ← Set.ncard_prod]
  refine Set.ncard_le_ncard (t := twoSidedWordSet Z m ×ˢ twoSidedWordSet Z n) ?_
  rintro _ ⟨w, hw, rfl⟩; obtain ⟨x, hxZ, hxw⟩ := mem_twoSidedWordSet_iff.mp hw
  refine ⟨⟨x, hxZ, fun i ↦ hxw ⟨i.val, by omega⟩⟩,
    ⟨(⇑(twoSidedShift A))^[m] x, hZ.iterate m hxZ, fun j ↦ ?_⟩⟩
  rw [twoSidedShift_iterate_apply]; simpa only [Nat.cast_add] using hxw ⟨j.val + m, by omega⟩

private lemma coverEntropy_twoSidedShift_aux {A : Type*} [Finite A] [UniformSpace A]
    [DiscreteUniformity A] {Z : Set (ℤ → A)} (hZ : ⇑(twoSidedShift A) '' Z = Z) :
    coverEntropy ⇑(twoSidedShift A) Z = expGrowthSup (fun n ↦ ((twoSidedWordSet Z n).ncard : ℝ≥0∞))
      ∧ coverEntropyInf ⇑(twoSidedShift A) Z =
        expGrowthInf (fun n ↦ ((twoSidedWordSet Z n).ncard : ℝ≥0∞)) := by
  refine coverEntropy_eq_of_hasBasis hasBasis_pi_int_discrete ⟨0, trivial⟩
    (fun _ _ hab ↦ Nat.cast_le.mpr (ncard_twoSidedWordSet_monotone Z hab)) (2 * ·) fun m _ ↦
    (eventually_ge_atTop 1).mono fun n hn ↦ ?_
  suffices coverMincard ⇑(twoSidedShift A) Z
      {p : (ℤ → A) × (ℤ → A) | ∀ j : ℤ, _root_.abs j ≤ (m : ℤ) → p.1 j = p.2 j} n =
      ((twoSidedWordSet Z (n + 2 * m)).ncard : ℕ∞) by rw [this, ENat.toENNReal_coe]
  have hsym_it : ∀ (r : ℕ) (x : ℤ → A) (z : ℤ),
      (⇑(twoSidedShift A).symm)^[r] x z = x (z - (r : ℤ)) := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih =>
      intro x z; rw [Function.iterate_succ_apply', twoSidedShift_symm_apply, ih]; congr 1; omega
  have hZ_symm : ∀ k : ℕ, (⇑(twoSidedShift A).symm)^[k] '' Z = Z := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ', Set.image_comp, ih]; ext x; refine ⟨?_, fun hxZ ↦
        ⟨twoSidedShift A x, hZ ▸ mem_image_of_mem _ hxZ, Homeomorph.symm_apply_apply _ _⟩⟩
      rintro ⟨a, haZ, rfl⟩; rw [← hZ] at haZ; rcases haZ with ⟨b, hbZ, rfl⟩
      rwa [Homeomorph.symm_apply_apply]
  let f : (ℤ → A) → (Fin (n + 2 * m) → A) := fun x k ↦ x ((k.val : ℤ) - (m : ℤ))
  have himg : f '' Z = twoSidedWordSet Z (n + 2 * m) := by
    ext w; simp only [mem_image, mem_twoSidedWordSet_iff, funext_iff, f]
    refine ⟨fun ⟨x, hxZ, hxw⟩ ↦ ⟨(⇑(twoSidedShift A).symm)^[m] x,
      hZ_symm m ▸ mem_image_of_mem _ hxZ, fun k ↦ (hsym_it m x k.val).trans (hxw k)⟩,
      fun ⟨y, hyZ, hyw⟩ ↦ ?_⟩
    have hmaps : MapsTo ⇑(twoSidedShift A) Z Z := fun z hz ↦ hZ ▸ mem_image_of_mem _ hz
    exact ⟨(⇑(twoSidedShift A))^[m] y, hmaps.iterate m hyZ, fun k ↦ by
      rw [twoSidedShift_iterate_apply, _root_.sub_add_cancel]; exact hyw k⟩
  rw [← himg]; refine coverMincard_eq_ncard_image_of_equiv f fun x y ↦ ?_
  simp only [mem_dynEntourage, mem_ofPred_eq, twoSidedShift_iterate_apply, funext_iff, f]
  refine ⟨fun h ⟨r, hr⟩ ↦ ?_, fun h k hk j hj ↦ ?_⟩
  · by_cases hle : (r : ℤ) ≤ 2 * (m : ℤ)
    · simpa using h 0 (by omega) ((r : ℤ) - (m : ℤ)) (abs_le.mpr ⟨by omega, by omega⟩)
    · simpa only [show (m : ℤ) + ((r - 2 * m : ℕ) : ℤ) = (r : ℤ) - (m : ℤ) by omega] using
        h (r - 2 * m) (by omega) (m : ℤ) (by rw [abs_of_nonneg (Nat.cast_nonneg m)])
  · have := abs_le.mp hj; let r : ℕ := (j + (k : ℤ) + (m : ℤ)).toNat
    simpa only [show (r : ℤ) - (m : ℤ) = j + (k : ℤ) by omega] using h ⟨r, by omega⟩

/-- Exact word-complexity formula for `coverEntropy ⇑(twoSidedShift A) Z` on a bi-invariant subset
$\sigma(Z) = Z$ over a finite discrete alphabet. -/
theorem coverEntropy_twoSidedShift_eq_expGrowthSup {A : Type*} [Finite A] [UniformSpace A]
    [DiscreteUniformity A] {Z : Set (ℤ → A)} (hZ : ⇑(twoSidedShift A) '' Z = Z) :
    coverEntropy ⇑(twoSidedShift A) Z =
      expGrowthSup fun n ↦ ((twoSidedWordSet Z n).ncard : ℝ≥0∞) :=
  (coverEntropy_twoSidedShift_aux hZ).1

/-- Exact word-complexity formula for lower Bowen–Dinaburg entropy `coverEntropyInf` on a
bi-invariant subset $\sigma(Z) = Z$ over a finite discrete alphabet. -/
theorem coverEntropyInf_twoSidedShift_eq_expGrowthInf {A : Type*} [Finite A] [UniformSpace A]
    [DiscreteUniformity A] {Z : Set (ℤ → A)} (hZ : ⇑(twoSidedShift A) '' Z = Z) :
    coverEntropyInf ⇑(twoSidedShift A) Z =
      expGrowthInf fun n ↦ ((twoSidedWordSet Z n).ncard : ℝ≥0∞) :=
  (coverEntropy_twoSidedShift_aux hZ).2

/-- Coincidence of lower and upper exponential word-complexity growth rates for bi-invariant
$Z \subseteq A^{\mathbb{Z}}$ over a finite discrete alphabet. -/
theorem expGrowthInf_twoSidedWordSet_eq_expGrowthSup {A : Type*} [Finite A] [UniformSpace A]
    [DiscreteUniformity A] {Z : Set (ℤ → A)} (hZ : ⇑(twoSidedShift A) '' Z = Z) :
    expGrowthInf (fun n ↦ ((twoSidedWordSet Z n).ncard : ℝ≥0∞)) =
      expGrowthSup (fun n ↦ ((twoSidedWordSet Z n).ncard : ℝ≥0∞)) := by
  have hmaps : MapsTo ⇑(twoSidedShift A) Z Z := fun z hz ↦ hZ ▸ mem_image_of_mem _ hz
  rw [← coverEntropyInf_twoSidedShift_eq_expGrowthInf hZ,
    ← coverEntropy_twoSidedShift_eq_expGrowthSup hZ]
  exact coverEntropyInf_eq_coverEntropy _ hmaps

/-- Full two-sided shift entropy $h_{\mathrm{top}}(\sigma, A^{\mathbb{Z}}) = \log(\# A)$ for any
finite discrete alphabet $A$. -/
theorem coverEntropy_twoSidedShift_univ (A : Type*) [Fintype A] [UniformSpace A]
    [DiscreteUniformity A] :
    coverEntropy ⇑(twoSidedShift A) Set.univ = ENNReal.log (Fintype.card A) := by
  rcases isEmpty_or_nonempty A with hA | hA
  · rw [show (Set.univ : Set (ℤ → A)) = ∅ from eq_empty_of_forall_notMem fun x _ ↦ hA.false (x 0),
      coverEntropy_empty, Fintype.card_eq_zero, Nat.cast_zero, ENNReal.log_zero]
  · let a₀ : A := Classical.choice hA
    have huniv_img : ⇑(twoSidedShift A) '' (Set.univ : Set (ℤ → A)) = Set.univ := by
      rw [Set.image_univ, (twoSidedShift A).surjective.range_eq]
    rw [coverEntropy_twoSidedShift_eq_expGrowthSup huniv_img, ← expGrowthSup_pow]; congr 1; ext n
    have hw_univ : twoSidedWordSet (Set.univ : Set (ℤ → A)) n = Set.univ := by
      ext w; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
      let x : ℤ → A := fun z ↦ if hz : 0 ≤ z ∧ z < (n : ℤ) then w ⟨z.toNat, by omega⟩ else a₀
      refine ⟨x, trivial, fun k ↦ ?_⟩; dsimp only [x]
      rw [dite_eq_left ⟨Nat.cast_nonneg k, Nat.cast_lt.mpr k.isLt⟩]; congr 1
    rw [hw_univ, Set.ncard_univ, Nat.card_eq_fintype_card]; simp

/-- One-sided topological Markov subshift
$\Sigma_R^+ = \{x \in A^{\mathbb{N}} \mid \forall k \in \mathbb{N},\; R(x_k, x_{k+1})\}$. -/
def markovSubshift {A : Type*} (R : A → A → Prop) : Set (ℕ → A) :=
  {x | ∀ k : ℕ, R (x k) (x (k + 1))}

/-- Definitional unfolding of `markovSubshift`. -/
theorem markovSubshift_def {A : Type*} (R : A → A → Prop) :
    markovSubshift R = {x | ∀ k : ℕ, R (x k) (x (k + 1))} := rfl

/-- Membership characterization for `markovSubshift R`. -/
@[simp, grind =] theorem mem_markovSubshift_iff {A : Type*} {R : A → A → Prop} {x : ℕ → A} :
    x ∈ markovSubshift R ↔ ∀ k : ℕ, R (x k) (x (k + 1)) := Iff.rfl

/-- Forward shift invariance of `markovSubshift R` under `oneSidedShift`. -/
theorem mapsTo_oneSidedShift_markovSubshift {A : Type*} (R : A → A → Prop) :
    MapsTo oneSidedShift (markovSubshift R) (markovSubshift R) :=
  fun x hx k ↦ by simpa only [oneSidedShift_apply, add_right_comm] using hx (k + 1)

/-- Positive and negative membership witnesses on a nontrivial alphabet for `markovSubshift`. -/
theorem exists_mem_and_not_mem_markovSubshift {A : Type*} [Nontrivial A] :
    ∃ (R : A → A → Prop) (x y : ℕ → A),
      x ∈ markovSubshift R ∧ y ∉ markovSubshift R := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne A
  exact ⟨fun i j ↦ i = a ∧ j = a, fun _ ↦ a, fun _ ↦ b, fun _ ↦ ⟨rfl, rfl⟩,
    fun hy ↦ hab (hy 0).1.symm⟩

/-- The $0$–$1$ transition adjacency matrix $M_R \in \{0, 1\}^{A \times A}$ of a relation
$R : A \to A \to \mathrm{Prop}$. -/
noncomputable def markovAdjMatrix {A : Type*} (R : A → A → Prop) : Matrix A A ℝ :=
  Matrix.of fun i j ↦ @ite ℝ (R i j) (Classical.propDecidable _) 1 0

/-- Definitional unfolding of `markovAdjMatrix`. -/
theorem markovAdjMatrix_def {A : Type*} (R : A → A → Prop) :
    markovAdjMatrix R = Matrix.of fun i j ↦ @ite ℝ (R i j) (Classical.propDecidable _) 1 0 := rfl

/-- Entry `(i, j)` of `markovAdjMatrix R` equals `1` when `R i j` holds. -/
@[simp, grind =] theorem markovAdjMatrix_apply_of_rel {A : Type*} {R : A → A → Prop} {i j : A}
    (h : R i j) : markovAdjMatrix R i j = 1 := ite_eq_left h

/-- Entry `(i, j)` of `markovAdjMatrix R` equals `0` when `¬ R i j`. -/
@[simp, grind =] theorem markovAdjMatrix_apply_of_not_rel {A : Type*} {R : A → A → Prop} {i j : A}
    (h : ¬ R i j) : markovAdjMatrix R i j = 0 := ite_eq_right h

private lemma mem_oneSidedWordSet_markovSubshift_succ_iff {A : Type*} {R : A → A → Prop}
    (hM : (markovAdjMatrix R).IsIrreducible) {n : ℕ} {w : Fin (n + 1) → A} :
    w ∈ oneSidedWordSet (markovSubshift R) (n + 1) ↔
      ∀ k : Fin n, R (w k.castSucc) (w k.succ) := by
  refine ⟨fun ⟨x, hx, hxw⟩ k ↦ ?_, fun hw ↦ ?_⟩
  · rw [← hxw k.castSucc, ← hxw k.succ]; exact hx k.val
  · have hsucc : ∀ a : A, ∃ b : A, R a b := fun a ↦ by
      let _ : Quiver A := (markovAdjMatrix R).toQuiver
      obtain ⟨p, hp⟩ := hM.connected a a
      have hf : ∀ {x y : A} (q : Quiver.Path x y), 0 < q.length →
          ∃ z : A, 0 < markovAdjMatrix R x z := by
        intro x y q hq; induction q with
        | nil => simp at hq
        | @cons b c q' e ih =>
          rcases eq_or_ne q'.length 0 with h0 | hpos
          · have hxb := Quiver.Path.eq_of_length_zero q' h0; subst hxb; exact ⟨c, e.down⟩
          · exact ih (Nat.pos_of_ne_zero hpos)
      obtain ⟨b, hb⟩ := hf p hp
      exact ⟨b, by by_contra hnot; rw [markovAdjMatrix_apply_of_not_rel hnot] at hb; linarith⟩
    choose next hnext using hsucc
    let x : ℕ → A := fun k ↦ if hk : k ≤ n then w ⟨k, Nat.lt_succ_of_le hk⟩ else
      next^[k - n] (w (Fin.last n))
    refine ⟨x, fun k ↦ ?_, fun k ↦ dite_eq_left (Nat.le_of_lt_succ k.isLt)⟩; dsimp only [x]
    by_cases hk : k < n
    · have hk1 : k + 1 ≤ n := hk; rw [dite_eq_left hk.le, dite_eq_left hk1]; exact hw ⟨k, hk⟩
    · rcases eq_or_lt_of_le (not_lt.mp hk) with rfl | hgt
      · rw [dite_eq_left le_rfl, dite_eq_right (by omega), Nat.add_sub_cancel_left]; exact hnext _
      · rw [dite_eq_right (by omega), dite_eq_right (by omega),
          show k + 1 - n = (k - n) + 1 by omega, Function.iterate_succ_apply']; exact hnext _

/-- For an irreducible Markov transition relation $R$, $\# \mathcal{W}_{n+1}(\Sigma_R^+)$ equals
the total matrix entry sum $\sum_{i, j \in A} (M_R^n)_{i j}$. -/
theorem ncard_oneSidedWordSet_markovSubshift_succ {A : Type*} [Fintype A] [DecidableEq A]
    {R : A → A → Prop} (hM : (markovAdjMatrix R).IsIrreducible) (n : ℕ) :
    ((oneSidedWordSet (markovSubshift R) (n + 1)).ncard : ℝ) =
      ∑ i : A, ∑ j : A, ((markovAdjMatrix R) ^ n) i j := by
  classical
  have hcons_sum : ∀ {m : ℕ} (f : (Fin (m + 1) → A) → ℝ),
      ∑ w : Fin (m + 1) → A, f w = ∑ a : A, ∑ u : Fin m → A, f (Fin.cons (α := fun _ ↦ A) a u) :=
    fun {m} f ↦ (((Fin.consEquiv fun _ : Fin (m + 1) ↦ A).sum_comp f).symm.trans
      (Fintype.sum_prod_type _))
  have hrow : ∀ (m : ℕ) (i : A), ∑ j : A, ((markovAdjMatrix R) ^ m) i j =
      ∑ u : Fin m → A,
        if ∀ k : Fin m, R (Fin.cons (α := fun _ ↦ A) i u k.castSucc)
          (Fin.cons (α := fun _ ↦ A) i u k.succ) then 1 else 0 := fun m ↦ by
    induction m with
    | zero => intro i; simp [pow_zero, Matrix.one_apply]
    | succ m ih =>
      intro i; simp_rw [pow_succ', Matrix.mul_apply]; rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ih]; symm; rw [hcons_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hR : R i l <;> simp [Fin.forall_fin_succ, hR]
  simp_rw [hrow n]
  rw [← hcons_sum (fun w : Fin (n + 1) → A ↦
    if ∀ k : Fin n, R (w k.castSucc) (w k.succ) then (1 : ℝ) else 0), Finset.sum_boole]; congr 1
  rw [← Set.ncard_coe_finset]; congr 1; ext w
  simp [mem_oneSidedWordSet_markovSubshift_succ_iff hM]

/-- Perron–Frobenius entropy formula $h_{\mathrm{top}}(\sigma, \Sigma_R^+) = \log \lambda(M_R)$ for
an irreducible topological Markov shift over a nonempty finite discrete alphabet. -/
theorem coverEntropy_oneSidedShift_markovSubshift {A : Type*} [Fintype A] [Nonempty A]
    [UniformSpace A] [DiscreteUniformity A] {R : A → A → Prop}
    (hM : (markovAdjMatrix R).IsIrreducible) :
    coverEntropy oneSidedShift (markovSubshift R) =
      ENNReal.log (ENNReal.ofReal (Matrix.ruelleEigenvalue hM 0)) := by
  classical
  rw [coverEntropy_oneSidedShift_eq_expGrowthSup,
    ← Monotone.expGrowthSup_add_const (fun a b hab ↦
      Nat.cast_le.mpr (ncard_oneSidedWordSet_monotone _ hab)) 1]
  have htend := Matrix.tendsto_log_ruellePartitionFunction_div hM 0
  have hpart : ∀ n : ℕ, Matrix.ruellePartitionFunction (markovAdjMatrix R) 0 n =
      ((oneSidedWordSet (markovSubshift R) (n + 1)).ncard : ℝ) := fun n ↦ by
    rw [Matrix.ruellePartitionFunction_def, Matrix.ruelleMatrix_zero_potential,
      ncard_oneSidedWordSet_markovSubshift_succ hM n]
  simp_rw [hpart] at htend
  have hev : ∀ᶠ n : ℕ in atTop,
      ENNReal.log ((oneSidedWordSet (markovSubshift R) (n + 1)).ncard : ℝ≥0∞) / (n : EReal) =
        ((Real.log ((oneSidedWordSet (markovSubshift R) (n + 1)).ncard : ℝ) /
          (n : ℝ) : ℝ) : EReal) :=
    (eventually_ge_atTop 1).mono fun n _ ↦ by
      rw [← ENNReal.ofReal_natCast, ENNReal.log_ofReal_of_pos
        (hpart n ▸ Matrix.ruellePartitionFunction_pos hM 0 n), EReal.coe_div]; rfl
  rw [expGrowthSup, ((EReal.tendsto_coe.mpr htend).congr'
      (hev.mono fun _ hn ↦ hn.symm)).limsup_eq,
    ENNReal.log_ofReal_of_pos (Matrix.ruelleEigenvalue_pos hM 0), Matrix.spectralPressure_def]

/-- Identification of `coverEntropy oneSidedShift (markovSubshift R)` with zero-potential spectral
pressure `Matrix.spectralPressure hM 0`. -/
theorem coverEntropy_oneSidedShift_markovSubshift_eq_spectralPressure {A : Type*} [Fintype A]
    [Nonempty A] [UniformSpace A] [DiscreteUniformity A] {R : A → A → Prop}
    (hM : (markovAdjMatrix R).IsIrreducible) :
    coverEntropy oneSidedShift (markovSubshift R) =
      ((Matrix.spectralPressure hM 0 : ℝ) : EReal) := by
  rw [coverEntropy_oneSidedShift_markovSubshift hM,
    ENNReal.log_ofReal_of_pos (Matrix.ruelleEigenvalue_pos hM 0), Matrix.spectralPressure_def]

/-- The one-sided golden-mean subshift $\Sigma_{\mathrm{GM}}^+ \subseteq \{0, 1\}^{\mathbb{N}}$
forbidding adjacent $1$s. -/
def goldenMeanSubshift : Set (ℕ → Fin 2) :=
  markovSubshift (fun i j : Fin 2 ↦ ¬ (i = 1 ∧ j = 1))

/-- Definitional unfolding of `goldenMeanSubshift`. -/
theorem goldenMeanSubshift_def :
    goldenMeanSubshift = markovSubshift (fun i j : Fin 2 ↦ ¬ (i = 1 ∧ j = 1)) := rfl

/-- Membership characterization for `goldenMeanSubshift`. -/
@[simp, grind =] theorem mem_goldenMeanSubshift_iff {x : ℕ → Fin 2} :
    x ∈ goldenMeanSubshift ↔ ∀ k : ℕ, ¬ (x k = 1 ∧ x (k + 1) = 1) := Iff.rfl

/-- Identification of the golden-mean transition adjacency matrix with `Matrix.goldenMeanMatrix`. -/
theorem markovAdjMatrix_goldenMean :
    markovAdjMatrix (fun i j : Fin 2 ↦ ¬ (i = 1 ∧ j = 1)) = Matrix.goldenMeanMatrix := by
  ext i j; by_cases h : i = 1 ∧ j = 1
  · rw [markovAdjMatrix_apply_of_not_rel (not_not.mpr h), Matrix.goldenMeanMatrix_apply,
      ite_eq_left h]
  · rw [markovAdjMatrix_apply_of_rel h, Matrix.goldenMeanMatrix_apply, ite_eq_right h]

/-- Exact Fibonacci word complexity $\# \mathcal{W}_n(\Sigma_{\mathrm{GM}}^+) = F_{n+2}$ for every
$n \in \mathbb{N}$. -/
theorem ncard_oneSidedWordSet_goldenMeanSubshift (n : ℕ) :
    (oneSidedWordSet goldenMeanSubshift n).ncard = Nat.fib (n + 2) := by
  cases n with
  | zero => rw [ncard_oneSidedWordSet_zero ⟨fun _ ↦ 0, fun _ h ↦ by cases h.1⟩]; decide
  | succ m =>
    have hirr : (markovAdjMatrix (fun i j : Fin 2 ↦ ¬ (i = 1 ∧ j = 1))).IsIrreducible :=
      markovAdjMatrix_goldenMean ▸ Matrix.isIrreducible_goldenMeanMatrix
    have hreal := ncard_oneSidedWordSet_markovSubshift_succ hirr m
    rw [markovAdjMatrix_goldenMean] at hreal
    have hsum : ∀ r : ℕ, ∑ i : Fin 2, ∑ j : Fin 2, (Matrix.goldenMeanMatrix ^ r) i j =
        (Nat.fib (r + 3) : ℝ) := fun r ↦ by
      have hrec : ∀ k : ℕ, (Matrix.goldenMeanMatrix ^ (k + 2)) =
          Matrix.goldenMeanMatrix ^ (k + 1) + Matrix.goldenMeanMatrix ^ k := fun k ↦ by
        have hsq : Matrix.goldenMeanMatrix ^ 2 = Matrix.goldenMeanMatrix + 1 := by
          ext i j; rw [sq, Matrix.mul_apply, Fin.sum_univ_two]; fin_cases i <;> fin_cases j <;> simp
        rw [pow_add, hsq, mul_add, mul_one, ← pow_succ]
      induction r using Nat.strongRecOn with
      | ind r ih =>
        match r with
        | 0 =>
          rw [pow_zero, zero_add, show Nat.fib 3 = 2 by decide]; simp [Fin.sum_univ_two]; norm_num
        | 1 => rw [pow_one, show Nat.fib 4 = 3 by decide]; simp [Fin.sum_univ_two]; norm_num
        | k + 2 =>
          simp_rw [hrec k, Matrix.add_apply, Finset.sum_add_distrib]
          rw [ih (k + 1) (by omega), ih k (by omega)]
          have hf : (Nat.fib (k + 5) : ℝ) = (Nat.fib (k + 3) : ℝ) + (Nat.fib (k + 4) : ℝ) := by
            exact_mod_cast Nat.fib_add_two (n := k + 3)
          rw [show k + 2 + 3 = k + 5 by omega, show k + 1 + 3 = k + 4 by omega]; linarith
    exact Nat.cast_injective (R := ℝ) (hreal.trans (hsum m))

/-- Exact topological entropy $h_{\mathrm{top}}(\sigma, \Sigma_{\mathrm{GM}}^+) =
\log\bigl(\frac{1 + \sqrt{5}}{2}\bigr)$ for the discrete uniformity $\bot$ on $\mathrm{Fin}\, 2$. -/
theorem coverEntropy_oneSidedShift_goldenMeanSubshift :
    @coverEntropy (ℕ → Fin 2) (@Pi.uniformSpace ℕ (fun _ ↦ Fin 2) fun _ ↦ ⊥)
      oneSidedShift goldenMeanSubshift =
      ENNReal.log (ENNReal.ofReal ((1 + Real.sqrt 5) / 2)) := by
  let _ : UniformSpace (Fin 2) := ⊥
  have hirr : (markovAdjMatrix (fun i j : Fin 2 ↦ ¬ (i = 1 ∧ j = 1))).IsIrreducible :=
    markovAdjMatrix_goldenMean ▸ Matrix.isIrreducible_goldenMeanMatrix
  rw [goldenMeanSubshift_def, coverEntropy_oneSidedShift_markovSubshift hirr]
  let v := Matrix.ruelleRightEigenvector Matrix.isIrreducible_goldenMeanMatrix 0
  have hv_pos := Matrix.ruelleRightEigenvector_pos Matrix.isIrreducible_goldenMeanMatrix 0
  have heig_vec : Matrix.ruelleMatrix
      (markovAdjMatrix (fun i j : Fin 2 ↦ ¬ (i = 1 ∧ j = 1))) 0 *ᵥ v =
      ((1 + Real.sqrt 5) / 2) • v := by
    rw [markovAdjMatrix_goldenMean,
      Matrix.mulVec_ruelleRightEigenvector Matrix.isIrreducible_goldenMeanMatrix 0,
      Matrix.ruelleEigenvalue_goldenMeanMatrix_zero]
  rw [(Matrix.eq_ruelleEigenvalue_of_mulVec_eq_smul_of_nonneg hirr 0 (fun i ↦ (hv_pos i).le)
    (fun h ↦ (hv_pos 0).ne' (congrFun h 0)) heig_vec).symm]

/-- Strict bounds $0 < h_{\mathrm{top}}(\sigma, \Sigma_{\mathrm{GM}}^+) < \log 2$ for the
golden-mean subshift. -/
theorem coverEntropy_oneSidedShift_goldenMeanSubshift_mem_Ioo :
    @coverEntropy (ℕ → Fin 2) (@Pi.uniformSpace ℕ (fun _ ↦ Fin 2) fun _ ↦ ⊥)
      oneSidedShift goldenMeanSubshift ∈ Set.Ioo 0 (ENNReal.log 2) := by
  rw [coverEntropy_oneSidedShift_goldenMeanSubshift]
  have hgt2 : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hlt3 : Real.sqrt 5 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨ENNReal.zero_lt_log_iff.mpr ?_, ENNReal.log_lt_log ?_⟩
  · rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  · rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith)

end Dynamics
