module

public import PaperLib.AlgebraicTopology.SteenrodAlgebra.MargolisDuality

/-!
# Thom's Antipode Recursion, Graded Dual Steenrod Modules, and Opposite Adem Relations

This module develops Thom's recursive antipode formula $\chi(\mathrm{Sq}^a)$, graded Steenrod
square modules (`AlgebraicTopology.GradedSqModule`) and their graded Adem and opposite-Adem
predicates, conjugate Steenrod operations and truncation-free suspended dual Steenrod modules, the
exterior model $E(\tau_0)$, word reversal under linear duality, opposite mod-$2$ Adem relations
under additive anti-homomorphisms, non-commutativity of $\mathcal{A}(2)$ witnessed on
$\widetilde{H}^*(\mathbb{RP}^4; \mathbb{F}_2)$, and double-duality involutivity of the normalized
antipode sequence.

## Main declarations

- `AlgebraicTopology.thomChi`, `AlgebraicTopology.sum_mul_thomChi_eq_zero`: Thom's recursive
  antipode sequence $\chi_s : \mathbb{N} \to A$ and its defining characteristic-$2$ identity
  $\sum_{i=0}^{a+1} s_{a+1-i}\,\chi_s(i) = 0$.
- `AlgebraicTopology.GradedSqModule`,
  `AlgebraicTopology.GradedSqModule.SatisfiesGradedAdem`,
  `AlgebraicTopology.GradedSqModule.SatisfiesOppositeGradedAdem`,
  `AlgebraicTopology.GradedSqModule.chiSq`,
  `AlgebraicTopology.GradedSqModule.untwistedDualModule`,
  `AlgebraicTopology.GradedSqModule.suspendedDualModule`,
  `AlgebraicTopology.GradedSqModule.exteriorSq1Module`: graded Steenrod modules over $\mathbb{F}_2$,
  graded Adem reversal under untwisted suspended duality, Thom-twisted suspended dual modules, and
  the exterior model $E(\tau_0)$.
- `AlgebraicTopology.SteenrodWord.evalWord`, `AlgebraicTopology.SatisfiesAdemRelations`,
  `AlgebraicTopology.SatisfiesOppositeAdemRelations`,
  `AlgebraicTopology.satisfiesOppositeAdemRelations_of_antiHom`,
  `AlgebraicTopology.rp4SqEnd`, `AlgebraicTopology.rp4SqEnd_one_mul_two_ne_two_mul_one`: word
  evaluation and reversal under `LinearMap.dualMap`, transfer of Adem relations to opposite Adem
  relations along additive anti-homomorphisms, low-degree Adem identities, and the
  $\widetilde{H}^*(\mathbb{RP}^4; \mathbb{F}_2)$ non-commutativity witness.
- `AlgebraicTopology.antipodeSq`, `AlgebraicTopology.thomChi_transportDualOp_antipodeSq`,
  `AlgebraicTopology.transportDualOp_antipodeSq_involutive`: normalized antipode sequence on
  $\mathrm{End}_R(M)$ and double-duality involutivity across symmetric $\theta : M \simeq_R M^*$.
-/

@[expose] public section

namespace AlgebraicTopology

/-! ### Part 1: Thom's Recursive Antipode Formula -/

section ThomAntipode

/-- Thom's recursive antipode $\chi_s(a)$ in a semiring $A$ associated to a sequence
$s : \mathbb{N} \to A$, defined by $\chi_s(0) = 1$ and
$\chi_s(a + 1) = \sum_{i=0}^{a} s_{a + 1 - i}\,\chi_s(i)$. -/
def thomChi {A : Type*} [Semiring A] (sq : ℕ → A) : ℕ → A
  | 0 => 1
  | a + 1 => ∑ i : Fin (a + 1), sq (a + 1 - i.val) * thomChi sq i.val
decreasing_by exact i.isLt

/-- Base evaluation $\chi_s(0) = 1$ for `AlgebraicTopology.thomChi`. -/
@[simp, grind =]
lemma thomChi_zero {A : Type*} [Semiring A] (sq : ℕ → A) : thomChi sq 0 = 1 := by
  rw [thomChi]

/-- Recursive step $\chi_s(a + 1) = \sum_{i=0}^{a} s_{a + 1 - i}\,\chi_s(i)$ for
`AlgebraicTopology.thomChi`. -/
lemma thomChi_succ {A : Type*} [Semiring A] (sq : ℕ → A) (a : ℕ) :
    thomChi sq (a + 1) = ∑ i : Fin (a + 1), sq (a + 1 - i.val) * thomChi sq i.val := by
  rw [thomChi]

/-- Explicit degree-$1$ formula $\chi_s(1) = s_1$. -/
@[simp]
theorem thomChi_one {A : Type*} [Semiring A] (sq : ℕ → A) : thomChi sq 1 = sq 1 := by
  rw [thomChi_succ, Fin.sum_univ_one]
  simp

/-- Explicit degree-$2$ formula $\chi_s(2) = s_2 + s_1^2$. -/
theorem thomChi_two {A : Type*} [Semiring A] (sq : ℕ → A) :
    thomChi sq 2 = sq 2 + sq 1 * sq 1 := by
  rw [thomChi_succ, Fin.sum_univ_two]
  simp

/-- Explicit degree-$3$ formula $\chi_s(3) = s_3 + s_2 s_1 + s_1 (s_2 + s_1^2)$. -/
theorem thomChi_three {A : Type*} [Semiring A] (sq : ℕ → A) :
    thomChi sq 3 = sq 3 + sq 2 * sq 1 + sq 1 * (sq 2 + sq 1 * sq 1) := by
  rw [thomChi_succ, Fin.sum_univ_three]
  simp [thomChi_two]

/-- Defining characteristic-$2$ antipode identity
$\sum_{i=0}^{a+1} s_{a + 1 - i}\,\chi_s(i) = 0$ whenever $s_0 = 1$. -/
theorem sum_mul_thomChi_eq_zero {A : Type*} [Ring A] [CharP A 2] (sq : ℕ → A) (h0 : sq 0 = 1)
    (a : ℕ) :
    ∑ i : Fin (a + 2), sq (a + 1 - i.val) * thomChi sq i.val = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, h0, one_mul, ← thomChi_succ sq a]
  exact CharTwo.add_self_eq_zero (thomChi sq (a + 1))

private lemma linearMap_add_self_eq_zero {R M N : Type*} [CommRing R] [CharP R 2]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N] (f : M →ₗ[R] N) :
    f + f = 0 :=
  LinearMap.ext fun x ↦ by
    rw [LinearMap.add_apply, LinearMap.zero_apply, ← one_smul R (f x), ← add_smul,
      CharTwo.add_self_eq_zero, zero_smul]

end ThomAntipode

/-! ### Part 2: Graded Steenrod Modules and Suspended Dual Actions -/

section GradedSteenrodModule

universe u

/-- Graded $\mathbb{F}_2$-module $M = (M_n)_{n \in \mathbb{N}}$ equipped with degree-shifting
Steenrod square operations $\mathrm{Sq}^a_n : M_n \to_{\mathbb{F}_2} M_{n+a}$. -/
@[ext]
structure GradedSqModule (M : ℕ → Type u)
    [∀ n, AddCommGroup (M n)] [∀ n, Module (ZMod 2) (M n)] where
  /-- The degree-$a$ Steenrod square action $\mathrm{Sq}^a_n : M_n \to_{\mathbb{F}_2} M_{n+a}$. -/
  sq : ∀ a n : ℕ, M n →ₗ[ZMod 2] M (n + a)

namespace GradedSqModule

variable {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [∀ n, Module (ZMod 2) (M n)]

/-- Transport a graded $\mathbb{F}_2$-linear map $M_n \to_{\mathbb{F}_2} M_m$ along an equality of
target degrees $m = m'$. -/
def castTarget {n m m' : ℕ} (h : m = m') (f : M n →ₗ[ZMod 2] M m) : M n →ₗ[ZMod 2] M m' :=
  h ▸ f

/-- Definitional unfolding of `AlgebraicTopology.GradedSqModule.castTarget`. -/
lemma castTarget_def {n m m' : ℕ} (h : m = m') (f : M n →ₗ[ZMod 2] M m) :
    castTarget h f = h ▸ f :=
  rfl

/-- Transporting the zero linear map along a target degree equality yields $0$. -/
@[simp]
lemma castTarget_zero {n m m' : ℕ} (h : m = m') :
    castTarget h (0 : M n →ₗ[ZMod 2] M m) = 0 := by
  cases h
  rfl

private lemma suspendedDual_castTarget_apply {N k m m' : ℕ} (h : m = m')
    (f : SuspendedDual M N k →ₗ[ZMod 2] SuspendedDual M N m) (α : SuspendedDual M N k)
    (p : {r : ℕ // r + m' = N}) :
    castTarget (M := SuspendedDual M N) h f α p =
      f α ⟨p.val, by have := p.property; omega⟩ := by
  cases h
  rfl

private lemma dual_apply_castTarget {n m m' N k : ℕ} (h : m = m') (hm' : m' + k = N)
    (α : SuspendedDual M N k) (f : M n →ₗ[ZMod 2] M m) (x : M n) :
    α ⟨m', hm'⟩ (castTarget h f x) = α ⟨m, by omega⟩ (f x) := by
  cases h
  rfl

/-- Predicate stating that `G : GradedSqModule M` satisfies $\mathrm{Sq}^0_n = \mathrm{id}_{M_n}$
and all graded mod-$2$ Adem relations for $0 < a < 2b$. -/
def SatisfiesGradedAdem (G : GradedSqModule M) : Prop :=
  (∀ n : ℕ, G.sq 0 n = LinearMap.id) ∧
  ∀ a b n : ℕ, 0 < a → a < 2 * b →
    (G.sq a (n + b)).comp (G.sq b n) =
      ∑ c : Fin (a / 2 + 1), ademCoeff a b c.val •
        (castTarget (by omega : (n + c.val) + (a + b - c.val) = (n + b) + a)
          (G.sq (a + b - c.val) (n + c.val))).comp (G.sq c.val n)

/-- Definitional unfolding of `AlgebraicTopology.GradedSqModule.SatisfiesGradedAdem`. -/
@[grind =]
lemma satisfiesGradedAdem_iff (G : GradedSqModule M) :
    G.SatisfiesGradedAdem ↔
      (∀ n : ℕ, G.sq 0 n = LinearMap.id) ∧
      ∀ a b n : ℕ, 0 < a → a < 2 * b →
        (G.sq a (n + b)).comp (G.sq b n) =
          ∑ c : Fin (a / 2 + 1), ademCoeff a b c.val •
            (castTarget (by omega : (n + c.val) + (a + b - c.val) = (n + b) + a)
              (G.sq (a + b - c.val) (n + c.val))).comp (G.sq c.val n) :=
  Iff.rfl

/-- Degree-$0$ normalization $\mathrm{Sq}^0_n = \mathrm{id}$ under `SatisfiesGradedAdem`. -/
lemma SatisfiesGradedAdem.sq_zero {G : GradedSqModule M} (hG : G.SatisfiesGradedAdem) (n : ℕ) :
    G.sq 0 n = LinearMap.id :=
  hG.1 n

/-- Graded mod-$2$ Adem relation for $0 < a < 2b$ under `SatisfiesGradedAdem`. -/
lemma SatisfiesGradedAdem.adem {G : GradedSqModule M} (hG : G.SatisfiesGradedAdem) {a b : ℕ}
    (ha : 0 < a) (hab : a < 2 * b) (n : ℕ) :
    (G.sq a (n + b)).comp (G.sq b n) =
      ∑ c : Fin (a / 2 + 1), ademCoeff a b c.val •
        (castTarget (by omega : (n + c.val) + (a + b - c.val) = (n + b) + a)
          (G.sq (a + b - c.val) (n + c.val))).comp (G.sq c.val n) :=
  hG.2 a b n ha hab

/-- Specializing the graded Adem relation to $(a, b) = (1, 1)$ gives
$\mathrm{Sq}^1_{n+1} \circ \mathrm{Sq}^1_n = 0$. -/
theorem SatisfiesGradedAdem.sq_one_comp_sq_one {G : GradedSqModule M}
    (hG : G.SatisfiesGradedAdem) (n : ℕ) :
    (G.sq 1 (n + 1)).comp (G.sq 1 n) = 0 := by
  rw [hG.adem Nat.one_pos (by omega) n]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  have hc : ademCoeff 1 1 c.val = 0 := by
    rw [(by have := c.isLt; omega : c.val = 0), ademCoeff_one_one_zero]
  rw [hc, zero_smul]

/-- Predicate stating that `G : GradedSqModule M` satisfies $\mathrm{Sq}^0_n = \mathrm{id}_{M_n}$
and all graded opposite mod-$2$ Adem relations for $0 < a < 2b$. -/
def SatisfiesOppositeGradedAdem (G : GradedSqModule M) : Prop :=
  (∀ n : ℕ, G.sq 0 n = LinearMap.id) ∧
  ∀ a b n : ℕ, 0 < a → a < 2 * b →
    (G.sq b (n + a)).comp (G.sq a n) =
      ∑ c : Fin (a / 2 + 1), ademCoeff a b c.val •
        (castTarget (by omega : (n + (a + b - c.val)) + c.val = (n + a) + b)
          (G.sq c.val (n + (a + b - c.val)))).comp (G.sq (a + b - c.val) n)

/-- Definitional unfolding of `AlgebraicTopology.GradedSqModule.SatisfiesOppositeGradedAdem`. -/
@[grind =]
lemma satisfiesOppositeGradedAdem_iff (G : GradedSqModule M) :
    G.SatisfiesOppositeGradedAdem ↔
      (∀ n : ℕ, G.sq 0 n = LinearMap.id) ∧
      ∀ a b n : ℕ, 0 < a → a < 2 * b →
        (G.sq b (n + a)).comp (G.sq a n) =
          ∑ c : Fin (a / 2 + 1), ademCoeff a b c.val •
            (castTarget (by omega : (n + (a + b - c.val)) + c.val = (n + a) + b)
              (G.sq c.val (n + (a + b - c.val)))).comp (G.sq (a + b - c.val) n) :=
  Iff.rfl

/-- Degree-$0$ normalization $\mathrm{Sq}^0_n = \mathrm{id}$ under
`SatisfiesOppositeGradedAdem`. -/
lemma SatisfiesOppositeGradedAdem.sq_zero {G : GradedSqModule M}
    (hG : G.SatisfiesOppositeGradedAdem) (n : ℕ) :
    G.sq 0 n = LinearMap.id :=
  hG.1 n

/-- Graded opposite mod-$2$ Adem relation for $0 < a < 2b$ under `SatisfiesOppositeGradedAdem`. -/
theorem SatisfiesOppositeGradedAdem.opposite_adem {G : GradedSqModule M}
    (hG : G.SatisfiesOppositeGradedAdem) {a b : ℕ} (ha : 0 < a) (hab : a < 2 * b) (n : ℕ) :
    (G.sq b (n + a)).comp (G.sq a n) =
      ∑ c : Fin (a / 2 + 1), ademCoeff a b c.val •
        (castTarget (by omega : (n + (a + b - c.val)) + c.val = (n + a) + b)
          (G.sq c.val (n + (a + b - c.val)))).comp (G.sq (a + b - c.val) n) :=
  hG.2 a b n ha hab

/-- Recursive conjugate Steenrod operation $\chi(\mathrm{Sq}^a)_n : M_n \to_{\mathbb{F}_2} M_{n+a}$
on `G : GradedSqModule M`. -/
def chiSq (G : GradedSqModule M) : ∀ a n : ℕ, M n →ₗ[ZMod 2] M (n + a)
  | 0, _ => LinearMap.id
  | a + 1, n =>
      ∑ i : Fin (a + 1),
        (castTarget (by omega : (n + i.val) + (a + 1 - i.val) = n + (a + 1))
          (G.sq (a + 1 - i.val) (n + i.val))).comp (G.chiSq i.val n)
decreasing_by exact i.isLt

/-- Degree-$0$ normalization $\chi(\mathrm{Sq}^0)_n = \mathrm{id}_{M_n}$. -/
@[simp, grind =]
lemma chiSq_zero (G : GradedSqModule M) (n : ℕ) :
    G.chiSq 0 n = LinearMap.id := by
  rw [chiSq]

/-- Recursive step for `AlgebraicTopology.GradedSqModule.chiSq`. -/
lemma chiSq_succ (G : GradedSqModule M) (a n : ℕ) :
    G.chiSq (a + 1) n =
      ∑ i : Fin (a + 1),
        (castTarget (by omega : (n + i.val) + (a + 1 - i.val) = n + (a + 1))
          (G.sq (a + 1 - i.val) (n + i.val))).comp (G.chiSq i.val n) := by
  rw [chiSq]

/-- Degree-$1$ identity $\chi(\mathrm{Sq}^1)_n = \mathrm{Sq}^1_n$. -/
@[simp]
lemma chiSq_one (G : GradedSqModule M) (n : ℕ) : G.chiSq 1 n = G.sq 1 n := by
  rw [chiSq_succ, Fin.sum_univ_one]
  simp only [Fin.val_zero, Nat.sub_zero, chiSq_zero, LinearMap.comp_id]
  rfl

/-- Thom's graded relation
$\sum_{i=0}^{a+1} \mathrm{Sq}^{a+1-i}_{n+i} \circ \chi(\mathrm{Sq}^i)_n = 0$ on any
`G : GradedSqModule M` satisfying `SatisfiesGradedAdem`. -/
theorem SatisfiesGradedAdem.sum_sq_comp_chiSq_eq_zero {G : GradedSqModule M}
    (hG : G.SatisfiesGradedAdem) (a n : ℕ) :
    ∑ i : Fin (a + 2),
      (castTarget (by omega : (n + i.val) + (a + 1 - i.val) = n + (a + 1))
        (G.sq (a + 1 - i.val) (n + i.val))).comp (G.chiSq i.val n) = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, ← G.chiSq_succ a n]
  have hlast :
      castTarget (by omega : (n + (a + 1)) + (a + 1 - (a + 1)) = n + (a + 1))
        (G.sq (a + 1 - (a + 1)) (n + (a + 1))) = LinearMap.id := by
    generalize_proofs h
    revert h
    rw [Nat.sub_self]
    intro h
    rw [hG.sq_zero (n + (a + 1))]
    rfl
  rw [hlast, LinearMap.id_comp, linearMap_add_self_eq_zero]

/-- Conjugate `GradedSqModule` $\chi(G)$ on $M$ acting via `GradedSqModule.chiSq`. -/
def chiModule (G : GradedSqModule M) : GradedSqModule M where
  sq a n := G.chiSq a n

/-- Action of `AlgebraicTopology.GradedSqModule.chiModule` agrees with
`AlgebraicTopology.GradedSqModule.chiSq`. -/
@[simp, grind =]
lemma chiModule_sq (G : GradedSqModule M) (a n : ℕ) :
    G.chiModule.sq a n = G.chiSq a n :=
  rfl

/-- Untwisted dual action of $\mathrm{Sq}^a$ on $(\Sigma^N DM)_k \to (\Sigma^N DM)_{k+a}$ via
$(\mathrm{Sq}^a_m)^*$. -/
def untwistedDualSq (G : GradedSqModule M) (N a k : ℕ) :
    SuspendedDual M N k →ₗ[ZMod 2] SuspendedDual M N (k + a) where
  toFun α p := (G.sq a p.val).dualMap (α ⟨p.val + a, by have := p.property; omega⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `AlgebraicTopology.GradedSqModule.untwistedDualSq`. -/
@[simp, grind =]
lemma untwistedDualSq_apply (G : GradedSqModule M) (N a k : ℕ)
    (α : SuspendedDual M N k) (p : {m : ℕ // m + (k + a) = N}) :
    G.untwistedDualSq N a k α p =
      (G.sq a p.val).dualMap (α ⟨p.val + a, by have := p.property; omega⟩) :=
  rfl

/-- Untwisted $N$-suspended dual `GradedSqModule` $\Sigma^N D^{\mathrm{un}} G$. -/
def untwistedDualModule (G : GradedSqModule M) (N : ℕ) : GradedSqModule (SuspendedDual M N) :=
  ⟨fun a k ↦ G.untwistedDualSq N a k⟩

/-- Action of `AlgebraicTopology.GradedSqModule.untwistedDualModule` agrees with
`AlgebraicTopology.GradedSqModule.untwistedDualSq`. -/
@[simp, grind =]
lemma untwistedDualModule_sq (G : GradedSqModule M) (N a k : ℕ) :
    (G.untwistedDualModule N).sq a k = G.untwistedDualSq N a k :=
  rfl

private lemma untwistedDualModule_comp_eq_sum {G : GradedSqModule M} {ι : Type*} [Fintype ι]
    {N p q k : ℕ} {coeff : ι → ZMod 2} {d₁ d₂ : ι → ℕ} (hd : ∀ c, d₁ c + d₂ c = p + q)
    (hrel : ∀ m : ℕ, (G.sq p (m + q)).comp (G.sq q m) =
      ∑ c : ι, coeff c •
        (castTarget (by have := hd c; omega : (m + d₂ c) + d₁ c = (m + q) + p)
          (G.sq (d₁ c) (m + d₂ c))).comp (G.sq (d₂ c) m)) :
    ((G.untwistedDualModule N).sq q (k + p)).comp ((G.untwistedDualModule N).sq p k) =
      ∑ c : ι, coeff c •
        (castTarget (by have := hd c; omega : (k + d₁ c) + d₂ c = (k + p) + q)
          ((G.untwistedDualModule N).sq (d₂ c) (k + d₁ c))).comp
            ((G.untwistedDualModule N).sq (d₁ c) k) := by
  ext α ⟨m, hm⟩ x
  simp only [untwistedDualModule_sq, LinearMap.comp_apply, untwistedDualSq_apply,
    LinearMap.dualMap_apply, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply,
    Pi.smul_apply]
  rw [← LinearMap.comp_apply _ _ x, hrel m, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [LinearMap.smul_apply, map_smul, suspendedDual_castTarget_apply]
  simp only [untwistedDualSq_apply, LinearMap.dualMap_apply, LinearMap.comp_apply]
  exact congrArg (coeff c • ·) (dual_apply_castTarget _ _ α _ _)

/-- Untwisted suspended duality reverses graded Adem relations: if $G$ satisfies
`SatisfiesGradedAdem`, then `G.untwistedDualModule N` satisfies `SatisfiesOppositeGradedAdem`. -/
theorem SatisfiesGradedAdem.untwistedDualModule {G : GradedSqModule M}
    (hG : G.SatisfiesGradedAdem) (N : ℕ) :
    (G.untwistedDualModule N).SatisfiesOppositeGradedAdem :=
  ⟨fun _ ↦ by ext α p x; rw [untwistedDualModule_sq, untwistedDualSq_apply, hG.sq_zero]; rfl,
    fun _ _ _ ha hab ↦ untwistedDualModule_comp_eq_sum (fun c ↦ by have := c.isLt; omega)
      (hG.adem ha hab)⟩

/-- Untwisted suspended duality reverses graded opposite Adem relations: if $G$ satisfies
`SatisfiesOppositeGradedAdem`, then `G.untwistedDualModule N` satisfies `SatisfiesGradedAdem`. -/
theorem SatisfiesOppositeGradedAdem.untwistedDualModule {G : GradedSqModule M}
    (hG : G.SatisfiesOppositeGradedAdem) (N : ℕ) :
    (G.untwistedDualModule N).SatisfiesGradedAdem :=
  ⟨fun _ ↦ by ext α p x; rw [untwistedDualModule_sq, untwistedDualSq_apply, hG.sq_zero]; rfl,
    fun _ _ _ ha hab ↦ untwistedDualModule_comp_eq_sum (fun c ↦ by have := c.isLt; omega)
      (hG.opposite_adem ha hab)⟩

/-- Thom-twisted dual action $\mathrm{Sq}^{a,\vee}_{N,k} : (\Sigma^N DM)_k \to (\Sigma^N DM)_{k+a}$
induced by $(\chi(\mathrm{Sq}^a)_m)^*$. -/
def dualSq (G : GradedSqModule M) (N a k : ℕ) :
    SuspendedDual M N k →ₗ[ZMod 2] SuspendedDual M N (k + a) :=
  G.chiModule.untwistedDualSq N a k

/-- Evaluation of `AlgebraicTopology.GradedSqModule.dualSq` at coordinate
`p : {m : ℕ // m + (k + a) = N}`. -/
@[simp, grind =]
lemma dualSq_apply (G : GradedSqModule M) (N a k : ℕ) (α : SuspendedDual M N k)
    (p : {m : ℕ // m + (k + a) = N}) :
    G.dualSq N a k α p = (G.chiSq a p.val).dualMap (α ⟨p.val + a, by have := p.property; omega⟩) :=
  rfl

/-- Degree-$0$ Thom-twisted dual action `GradedSqModule.dualSq` is the identity. -/
@[simp]
theorem dualSq_zero (G : GradedSqModule M) (N k : ℕ) : G.dualSq N 0 k = LinearMap.id := by
  ext α p x
  rw [dualSq_apply, chiSq_zero]
  rfl

/-- Nilpotence $(\mathrm{Sq}^{1,\vee})^2 = 0$ of `GradedSqModule.dualSq` when $G$ satisfies
`SatisfiesGradedAdem`. -/
theorem SatisfiesGradedAdem.dualSq_one_comp_dualSq_one {G : GradedSqModule M}
    (hG : G.SatisfiesGradedAdem) (N k : ℕ) :
    (G.dualSq N 1 (k + 1)).comp (G.dualSq N 1 k) = 0 := by
  ext α ⟨m, hm⟩ x
  simp only [LinearMap.comp_apply, dualSq_apply, LinearMap.dualMap_apply, chiSq_one,
    LinearMap.zero_apply, Pi.zero_apply]
  have h0 := LinearMap.congr_fun (hG.sq_one_comp_sq_one m) x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h0
  rw [h0, map_zero]

/-- $N$-suspended dual graded Steenrod module $\Sigma^N DG = \Sigma^N D^{\mathrm{un}}(\chi(G))$ on
`AlgebraicTopology.SuspendedDual`. -/
def suspendedDualModule (G : GradedSqModule M) (N : ℕ) : GradedSqModule (SuspendedDual M N) :=
  G.chiModule.untwistedDualModule N

/-- Action of `AlgebraicTopology.GradedSqModule.suspendedDualModule` agrees with
`AlgebraicTopology.GradedSqModule.dualSq`. -/
@[simp, grind =]
lemma suspendedDualModule_sq (G : GradedSqModule M) (N a k : ℕ) :
    (G.suspendedDualModule N).sq a k = G.dualSq N a k :=
  rfl

/-- Whenever the conjugate module `G.chiModule` satisfies `SatisfiesOppositeGradedAdem`, the
$N$-suspended dual module `G.suspendedDualModule N` satisfies `SatisfiesGradedAdem`. -/
theorem SatisfiesOppositeGradedAdem.suspendedDualModule_of_chiModule {G : GradedSqModule M}
    (hχ : G.chiModule.SatisfiesOppositeGradedAdem) (N : ℕ) :
    (G.suspendedDualModule N).SatisfiesGradedAdem :=
  hχ.untwistedDualModule N

/-- Graded Steenrod module on $M_n = \mathbb{F}_2$ modeling the exterior algebra $E(\tau_0)$ with
$\mathrm{Sq}^0_n = \mathrm{id}$, $\mathrm{Sq}^1_{2m} = \mathrm{id}$, $\mathrm{Sq}^1_{2m+1} = 0$,
and $\mathrm{Sq}^a_n = 0$ for $a \ge 2$. -/
def exteriorSq1Module : GradedSqModule (fun _ : ℕ ↦ ZMod 2) where
  sq a n :=
    match a with
    | 0 => LinearMap.id
    | 1 => if n % 2 = 0 then LinearMap.id else 0
    | _ + 2 => 0

private lemma exteriorSq1Module_sq_of_two_le {a : ℕ} (ha : 2 ≤ a) (n : ℕ) :
    exteriorSq1Module.sq a n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [add_comm 2 k]
  rfl

private lemma exteriorSq1Module_sq_one_comp_sq_one (n : ℕ) :
    (exteriorSq1Module.sq 1 (n + 1)).comp (exteriorSq1Module.sq 1 n) = 0 := by
  ext
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · simp [exteriorSq1Module, hn, (by omega : (n + 1) % 2 = 1)]
  · simp [exteriorSq1Module, hn]

/-- `GradedSqModule.exteriorSq1Module` satisfies `SatisfiesGradedAdem`. -/
theorem satisfiesGradedAdem_exteriorSq1Module : exteriorSq1Module.SatisfiesGradedAdem := by
  refine ⟨fun _ ↦ rfl, fun a b n ha hab ↦ ?_⟩
  have hlhs : (exteriorSq1Module.sq a (n + b)).comp (exteriorSq1Module.sq b n) = 0 := by
    rcases le_or_gt 2 a with ha2 | ha2
    · rw [exteriorSq1Module_sq_of_two_le ha2, LinearMap.zero_comp]
    · rcases le_or_gt 2 b with hb2 | hb2
      · rw [exteriorSq1Module_sq_of_two_le hb2, LinearMap.comp_zero]
      · obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 1 := by omega
        exact exteriorSq1Module_sq_one_comp_sq_one n
  rw [hlhs, eq_comm]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  rw [exteriorSq1Module_sq_of_two_le (by have := c.isLt; omega), castTarget_zero,
    LinearMap.zero_comp, smul_zero]

/-- `GradedSqModule.exteriorSq1Module` satisfies `SatisfiesOppositeGradedAdem`. -/
theorem satisfiesOppositeGradedAdem_exteriorSq1Module :
    exteriorSq1Module.SatisfiesOppositeGradedAdem := by
  refine ⟨fun _ ↦ rfl, fun a b n ha hab ↦ ?_⟩
  have hlhs : (exteriorSq1Module.sq b (n + a)).comp (exteriorSq1Module.sq a n) = 0 := by
    rcases le_or_gt 2 b with hb2 | hb2
    · rw [exteriorSq1Module_sq_of_two_le hb2, LinearMap.zero_comp]
    · rcases le_or_gt 2 a with ha2 | ha2
      · rw [exteriorSq1Module_sq_of_two_le ha2, LinearMap.comp_zero]
      · obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 1 := by omega
        exact exteriorSq1Module_sq_one_comp_sq_one n
  rw [hlhs, eq_comm]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  rw [exteriorSq1Module_sq_of_two_le (a := a + b - c.val) (by have := c.isLt; omega),
    LinearMap.comp_zero, smul_zero]

private lemma exteriorSq1Module_chiSq_eq_sq (a n : ℕ) :
    exteriorSq1Module.chiSq a n = exteriorSq1Module.sq a n :=
  match a, n with
  | 0, _ => by rw [chiSq]; rfl
  | 1, _ => by rw [chiSq_one]
  | a + 2, n => by
    rw [chiSq_succ, exteriorSq1Module_sq_of_two_le (by omega), Fin.sum_univ_castSucc,
      Finset.sum_eq_zero fun i _ ↦ ?_, zero_add]
    · simp only [Fin.val_last]
      rw [exteriorSq1Module_chiSq_eq_sq (a + 1) n]
      rcases a with _ | a'
      · exact exteriorSq1Module_sq_one_comp_sq_one n
      · rw [exteriorSq1Module_sq_of_two_le (by omega : 2 ≤ a' + 1 + 1), LinearMap.comp_zero]
    · simp only [Fin.val_castSucc]
      rw [exteriorSq1Module_sq_of_two_le (by have := i.isLt; omega), castTarget_zero,
        LinearMap.zero_comp]

/-- The conjugate module `exteriorSq1Module.chiModule` satisfies `SatisfiesOppositeGradedAdem`. -/
theorem satisfiesOppositeGradedAdem_chiModule_exteriorSq1Module :
    exteriorSq1Module.chiModule.SatisfiesOppositeGradedAdem := by
  have heq : exteriorSq1Module.chiModule = exteriorSq1Module := by
    ext a n
    simp [exteriorSq1Module_chiSq_eq_sq]
  rw [heq]
  exact satisfiesOppositeGradedAdem_exteriorSq1Module

/-- Every suspended dual `exteriorSq1Module.suspendedDualModule N` satisfies
`SatisfiesGradedAdem`. -/
theorem satisfiesGradedAdem_suspendedDualModule_exteriorSq1Module (N : ℕ) :
    (exteriorSq1Module.suspendedDualModule N).SatisfiesGradedAdem :=
  satisfiesOppositeGradedAdem_chiModule_exteriorSq1Module.suspendedDualModule_of_chiModule N

/-- On the $1$-suspended dual of `GradedSqModule.exteriorSq1Module`, $\mathrm{Sq}^1_0 \neq 0$. -/
theorem exteriorSq1Module_dualSq_one_zero_ne_zero :
    (exteriorSq1Module.suspendedDualModule 1).sq 1 0 ≠ 0 := fun h ↦ by
  have hval := LinearMap.congr_fun
    (congrFun (LinearMap.congr_fun h (fun _ ↦ LinearMap.id)) ⟨0, rfl⟩) (1 : ZMod 2)
  simp only [suspendedDualModule_sq, dualSq_apply, chiSq_one, LinearMap.dualMap_apply,
    LinearMap.id_apply, LinearMap.zero_apply, Pi.zero_apply] at hval
  exact one_ne_zero (hval : (1 : ZMod 2) = 0)

/-- Non-vacuity witness for `GradedSqModule.SatisfiesGradedAdem`. -/
theorem exists_satisfiesGradedAdem :
    ∃ G : GradedSqModule (fun _ ↦ ZMod 2), G.SatisfiesGradedAdem :=
  ⟨exteriorSq1Module, satisfiesGradedAdem_exteriorSq1Module⟩

/-- Non-tautology witness for `GradedSqModule.SatisfiesGradedAdem`. -/
theorem exists_not_satisfiesGradedAdem :
    ∃ G : GradedSqModule (fun _ ↦ ZMod 2), ¬ G.SatisfiesGradedAdem :=
  ⟨⟨fun _ _ ↦ 0⟩, fun h ↦ zero_ne_one (LinearMap.congr_fun (h.sq_zero 0) 1)⟩

/-- Non-vacuity witness for `GradedSqModule.SatisfiesOppositeGradedAdem`. -/
theorem exists_satisfiesOppositeGradedAdem :
    ∃ G : GradedSqModule (fun _ ↦ ZMod 2), G.SatisfiesOppositeGradedAdem :=
  ⟨exteriorSq1Module, satisfiesOppositeGradedAdem_exteriorSq1Module⟩

/-- Non-tautology witness for `GradedSqModule.SatisfiesOppositeGradedAdem`. -/
theorem exists_not_satisfiesOppositeGradedAdem :
    ∃ G : GradedSqModule (fun _ ↦ ZMod 2), ¬ G.SatisfiesOppositeGradedAdem :=
  ⟨⟨fun _ _ ↦ 0⟩, fun h ↦ zero_ne_one (LinearMap.congr_fun (h.sq_zero 0) 1)⟩

end GradedSqModule

end GradedSteenrodModule

/-! ### Part 3: Word Reversal, Opposite Adem Relations, and Non-Commutativity of $\mathcal{A}(2)$ -/

section OppositeAdemRelations

variable {A : Type*} [Semiring A] {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Evaluation $s_w = s_{a_1} \cdots s_{a_m} \in A$ of a word $w = [a_1, \dots, a_m]$ of Steenrod
indices via `List.prod`. -/
def SteenrodWord.evalWord (sq : ℕ → A) (w : List ℕ) : A :=
  (w.map sq).prod

/-- Definitional unfolding of `AlgebraicTopology.SteenrodWord.evalWord`. -/
lemma SteenrodWord.evalWord_def (sq : ℕ → A) (w : List ℕ) :
    SteenrodWord.evalWord sq w = (w.map sq).prod :=
  rfl

/-- Evaluation of the empty Steenrod word equals $1$. -/
@[simp, grind =]
lemma SteenrodWord.evalWord_nil (sq : ℕ → A) :
    SteenrodWord.evalWord sq [] = 1 :=
  rfl

/-- Cons unfolding of `AlgebraicTopology.SteenrodWord.evalWord`: $s_{a :: w} = s_a \cdot s_w$. -/
@[simp, grind =]
lemma SteenrodWord.evalWord_cons (sq : ℕ → A) (a : ℕ) (w : List ℕ) :
    SteenrodWord.evalWord sq (a :: w) = sq a * SteenrodWord.evalWord sq w :=
  List.prod_cons

/-- Under `LinearMap.dualMap`, evaluating a word $w$ of endomorphisms reverses the word:
$(s_w)^* = (s^*)_{w^{\mathrm{rev}}}$. -/
theorem SteenrodWord.dualMap_evalWord (sq : ℕ → Module.End R M) (w : List ℕ) :
    (SteenrodWord.evalWord sq w).dualMap =
      SteenrodWord.evalWord (fun a ↦ (sq a).dualMap) w.reverse := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [SteenrodWord.evalWord_cons, Module.End.mul_eq_comp, ← LinearMap.dualMap_comp_dualMap,
      ih, ← Module.End.mul_eq_comp]
    simp [SteenrodWord.evalWord_def]

/-- Predicate stating that a sequence $s : \mathbb{N} \to A$ in a semiring $A$ satisfies $s_0 = 1$
and all mod-$2$ Adem relations for $0 < a < 2b$. -/
def SatisfiesAdemRelations (sq : ℕ → A) : Prop :=
  sq 0 = 1 ∧
  ∀ a b : ℕ, 0 < a → a < 2 * b →
    sq a * sq b = ∑ c ∈ Finset.range (a / 2 + 1),
      ((ademCoeff a b c).val : A) * (sq (a + b - c) * sq c)

/-- Definitional unfolding of `AlgebraicTopology.SatisfiesAdemRelations`. -/
@[grind =]
lemma satisfiesAdemRelations_iff (sq : ℕ → A) :
    SatisfiesAdemRelations sq ↔
      sq 0 = 1 ∧
      ∀ a b : ℕ, 0 < a → a < 2 * b →
        sq a * sq b = ∑ c ∈ Finset.range (a / 2 + 1),
          ((ademCoeff a b c).val : A) * (sq (a + b - c) * sq c) :=
  Iff.rfl

/-- Degree-$0$ normalization $s_0 = 1$ under `SatisfiesAdemRelations`. -/
lemma SatisfiesAdemRelations.sq_zero {sq : ℕ → A} (h : SatisfiesAdemRelations sq) : sq 0 = 1 :=
  h.1

/-- Mod-$2$ Adem relation for $0 < a < 2b$ under `SatisfiesAdemRelations`. -/
lemma SatisfiesAdemRelations.adem {sq : ℕ → A} (h : SatisfiesAdemRelations sq) {a b : ℕ}
    (ha : 0 < a) (hab : a < 2 * b) :
    sq a * sq b = ∑ c ∈ Finset.range (a / 2 + 1),
      ((ademCoeff a b c).val : A) * (sq (a + b - c) * sq c) :=
  h.2 a b ha hab

/-- Predicate stating that a sequence $s : \mathbb{N} \to A$ in a semiring $A$ satisfies $s_0 = 1$
and all opposite mod-$2$ Adem relations for $0 < a < 2b$. -/
def SatisfiesOppositeAdemRelations (sq : ℕ → A) : Prop :=
  sq 0 = 1 ∧
  ∀ a b : ℕ, 0 < a → a < 2 * b →
    sq b * sq a = ∑ c ∈ Finset.range (a / 2 + 1),
      ((ademCoeff a b c).val : A) * (sq c * sq (a + b - c))

/-- Definitional unfolding of `AlgebraicTopology.SatisfiesOppositeAdemRelations`. -/
@[grind =]
lemma satisfiesOppositeAdemRelations_iff (sq : ℕ → A) :
    SatisfiesOppositeAdemRelations sq ↔
      sq 0 = 1 ∧
      ∀ a b : ℕ, 0 < a → a < 2 * b →
        sq b * sq a = ∑ c ∈ Finset.range (a / 2 + 1),
          ((ademCoeff a b c).val : A) * (sq c * sq (a + b - c)) :=
  Iff.rfl

/-- Degree-$0$ normalization $s_0 = 1$ under `SatisfiesOppositeAdemRelations`. -/
theorem SatisfiesOppositeAdemRelations.sq_zero {sq : ℕ → A}
    (h : SatisfiesOppositeAdemRelations sq) :
    sq 0 = 1 :=
  h.1

/-- Opposite mod-$2$ Adem relation for $0 < a < 2b$ under `SatisfiesOppositeAdemRelations`. -/
theorem SatisfiesOppositeAdemRelations.opposite_adem {sq : ℕ → A}
    (h : SatisfiesOppositeAdemRelations sq) {a b : ℕ} (ha : 0 < a) (hab : a < 2 * b) :
    sq b * sq a = ∑ c ∈ Finset.range (a / 2 + 1),
      ((ademCoeff a b c).val : A) * (sq c * sq (a + b - c)) :=
  h.2 a b ha hab

/-- Any additive anti-homomorphism $\phi : A \to+ B$ preserving $1$ sends sequences satisfying
`SatisfiesAdemRelations` to sequences satisfying `SatisfiesOppositeAdemRelations`. -/
theorem satisfiesOppositeAdemRelations_of_antiHom {B : Type*} [Semiring B] (ϕ : A →+ B)
    (h1 : ϕ 1 = 1) (hmul : ∀ x y : A, ϕ (x * y) = ϕ y * ϕ x) {sq : ℕ → A}
    (hAdem : SatisfiesAdemRelations sq) :
    SatisfiesOppositeAdemRelations (fun a ↦ ϕ (sq a)) := by
  refine ⟨by dsimp; rw [hAdem.sq_zero, h1], fun a b ha hab ↦ ?_⟩
  rw [← hmul (sq a) (sq b), hAdem.adem ha hab, map_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul, hmul]

/-- `LinearMap.dualMap` carries `SatisfiesAdemRelations` to `SatisfiesOppositeAdemRelations`. -/
theorem satisfiesOppositeAdemRelations_dualMap {sq : ℕ → Module.End R M}
    (hAdem : SatisfiesAdemRelations sq) :
    SatisfiesOppositeAdemRelations (fun a ↦ (sq a).dualMap) :=
  satisfiesOppositeAdemRelations_of_antiHom
    { toFun := LinearMap.dualMap, map_zero' := by ext; simp, map_add' := fun _ _ ↦ by ext; simp }
    rfl (fun _ _ ↦ rfl) hAdem

/-- `AlgebraicTopology.transportDualOp` carries `SatisfiesAdemRelations` to
`SatisfiesOppositeAdemRelations`. -/
theorem satisfiesOppositeAdemRelations_transportDualOp (θ : M ≃ₗ[R] (M →ₗ[R] R))
    {sq : ℕ → Module.End R M} (hAdem : SatisfiesAdemRelations sq) :
    SatisfiesOppositeAdemRelations (fun a ↦ transportDualOp θ (sq a)) :=
  satisfiesOppositeAdemRelations_of_antiHom (transportDualOp θ).toAddMonoidHom
    (transportDualOp_one θ) (transportDualOp_mul θ) hAdem

/-- Specializing `SatisfiesAdemRelations` to $(a, b) = (1, 1)$ gives $s_1^2 = 0$. -/
theorem sq_one_mul_sq_one_eq_zero_of_adem {sq : ℕ → A} (hAdem : SatisfiesAdemRelations sq) :
    sq 1 * sq 1 = 0 := by
  have h := hAdem.adem (a := 1) (b := 1) Nat.one_pos (by omega)
  rw [(rfl : 1 / 2 + 1 = 1), Finset.sum_range_one] at h
  simpa [ademCoeff_one_one_zero] using h

/-- Specializing `SatisfiesAdemRelations` to $(a, b) = (1, 2)$ gives $s_1 s_2 = s_3$. -/
theorem sq1_mul_sq2_eq_sq3_of_adem {sq : ℕ → A} (hAdem : SatisfiesAdemRelations sq) :
    sq 1 * sq 2 = sq 3 := by
  have h := hAdem.adem (a := 1) (b := 2) Nat.one_pos (by omega)
  rw [(rfl : 1 / 2 + 1 = 1), Finset.sum_range_one] at h
  simpa [ademCoeff_one_two_zero, ZMod.val_one, hAdem.sq_zero] using h

/-- Specializing `SatisfiesAdemRelations` to $(a, b) = (2, 2)$ gives $s_2^2 = s_3 s_1$. -/
theorem sq2_mul_sq2_eq_sq3_mul_sq1_of_adem {sq : ℕ → A} (hAdem : SatisfiesAdemRelations sq) :
    sq 2 * sq 2 = sq 3 * sq 1 := by
  have h := hAdem.adem (a := 2) (b := 2) (by omega) (by omega)
  rw [(rfl : 2 / 2 + 1 = 2), Finset.sum_range_succ, Finset.sum_range_one] at h
  simpa [ademCoeff_two_two_zero, ademCoeff_two_two_one, ZMod.val_one, hAdem.sq_zero] using h

/-- Under `SatisfiesAdemRelations`, $(s_1 s_2) s_1 = s_2^2$. -/
theorem sq1_sq2_comp_sq1_eq_sq2_sq2_of_adem {sq : ℕ → A} (hAdem : SatisfiesAdemRelations sq) :
    (sq 1 * sq 2) * sq 1 = sq 2 * sq 2 := by
  rw [sq1_mul_sq2_eq_sq3_of_adem hAdem, sq2_mul_sq2_eq_sq3_mul_sq1_of_adem hAdem]

/-- Steenrod square endomorphism family on
$\mathbb{F}_2^4 = \widetilde{H}^*(\mathbb{RP}^4; \mathbb{F}_2)$ (with basis $x, x^2, x^3, x^4$),
setting $\mathrm{Sq}^0 = 1$, $\mathrm{Sq}^1(x) = x^2$, $\mathrm{Sq}^1(x^3) = x^4$,
$\mathrm{Sq}^2(x^2) = x^4$, and $\mathrm{Sq}^a = 0$ for $a \ge 3$. -/
def rp4SqEnd : ℕ → Module.End (ZMod 2) ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2))
  | 0 => 1
  | _ + 3 => 0
  | 1 =>
      { toFun := fun v ↦ ((0, v.1.1), (0, v.2.1))
        map_add' := fun _ _ ↦ by ext <;> simp
        map_smul' := fun _ _ ↦ by ext <;> simp }
  | 2 =>
      { toFun := fun v ↦ ((0, 0), (0, v.1.2))
        map_add' := fun _ _ ↦ by ext <;> simp
        map_smul' := fun _ _ ↦ by ext <;> simp }

/-- On $\widetilde{H}^*(\mathbb{RP}^4; \mathbb{F}_2)$,
$\mathrm{Sq}^1 \mathrm{Sq}^2 = 0 \neq \mathrm{Sq}^2 \mathrm{Sq}^1$, witnessing non-commutativity of
$\mathcal{A}(2)$. -/
theorem rp4SqEnd_one_mul_two_ne_two_mul_one :
    rp4SqEnd 1 * rp4SqEnd 2 ≠ rp4SqEnd 2 * rp4SqEnd 1 := fun h ↦
  zero_ne_one
    (congrArg (fun w ↦ w.2.2) (LinearMap.congr_fun h ((1, 0), (0, 0))) : (0 : ZMod 2) = 1)

/-- `AlgebraicTopology.rp4SqEnd` satisfies `SatisfiesAdemRelations`. -/
theorem rp4SqEnd_satisfiesAdemRelations : SatisfiesAdemRelations rp4SqEnd := by
  refine ⟨rfl, fun a b ha hab ↦ ?_⟩
  have hprod : ∀ x y : ℕ, 0 < x → 0 < y → ¬ (x = 2 ∧ y = 1) →
      rp4SqEnd x * rp4SqEnd y = 0 := by
    intro x y _ _ h21
    match x, y with
    | 1, 1 | 1, 2 | 2, 2 => exact LinearMap.ext fun _ ↦ rfl
    | 2, 1 => exact False.elim (h21 ⟨rfl, rfl⟩)
    | 1, _ + 3 | 2, _ + 3 => exact mul_zero _
    | _ + 3, _ => exact zero_mul _
  rw [hprod a b ha (by omega) (by omega), eq_comm]
  refine Finset.sum_eq_zero fun c hc ↦ ?_
  rw [Finset.mem_range] at hc
  rcases eq_or_ne c 0 with rfl | hc0
  · rcases eq_or_ne (a + b) 2 with hab2 | hab2
    · obtain ⟨rfl, rfl⟩ : a = 1 ∧ b = 1 := by omega
      simp
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (by omega : 3 ≤ a + b)
      rw [(by rw [Nat.sub_zero, hk, add_comm 3 k]; rfl : rp4SqEnd (a + b - 0) = 0), zero_mul,
        mul_zero]
  · rw [hprod (a + b - c) c (by omega) (Nat.pos_of_ne_zero hc0) (by omega), mul_zero]

/-- `AlgebraicTopology.rp4SqEnd` violates `SatisfiesOppositeAdemRelations`: at $(a, b) = (1, 2)$,
$\mathrm{Sq}^2 \mathrm{Sq}^1 \neq \mathrm{Sq}^3 = 0$. -/
theorem not_satisfiesOppositeAdemRelations_rp4SqEnd :
    ¬ SatisfiesOppositeAdemRelations rp4SqEnd := fun hOpp ↦ by
  have h12 := hOpp.opposite_adem (a := 1) (b := 2) Nat.one_pos (by omega)
  rw [(rfl : 1 / 2 + 1 = 1), Finset.sum_range_one] at h12
  simp only [Nat.sub_zero, ademCoeff_one_two_zero, ZMod.val_one, Nat.cast_one] at h12
  exact zero_ne_one
    (congrArg (fun w ↦ w.2.2) (LinearMap.congr_fun h12 ((1, 0), (0, 0))).symm : (0 : ZMod 2) = 1)

/-- Linear duals of `AlgebraicTopology.rp4SqEnd` satisfy `SatisfiesOppositeAdemRelations`. -/
theorem satisfiesOppositeAdemRelations_dualMap_rp4SqEnd :
    SatisfiesOppositeAdemRelations (fun a ↦ (rp4SqEnd a).dualMap) :=
  satisfiesOppositeAdemRelations_dualMap rp4SqEnd_satisfiesAdemRelations

/-- On $(\widetilde{H}^*(\mathbb{RP}^4; \mathbb{F}_2))^*$,
$(\mathrm{Sq}^2)^* (\mathrm{Sq}^1)^* \neq (\mathrm{Sq}^1)^* (\mathrm{Sq}^2)^*$. -/
theorem dualMap_rp4SqEnd_two_mul_one_ne_one_mul_two :
    (rp4SqEnd 2).dualMap * (rp4SqEnd 1).dualMap ≠
      (rp4SqEnd 1).dualMap * (rp4SqEnd 2).dualMap :=
  fun h ↦ zero_ne_one (LinearMap.congr_fun
    (LinearMap.congr_fun h (LinearMap.snd _ _ _ ∘ₗ LinearMap.snd _ _ _)) ((1, 0), (0, 0)))

/-- Non-vacuity witness for `AlgebraicTopology.SatisfiesAdemRelations` on $\mathbb{F}_2^4$. -/
theorem exists_satisfiesAdemRelations :
    ∃ sq : ℕ → Module.End (ZMod 2) ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)),
      SatisfiesAdemRelations sq :=
  ⟨rp4SqEnd, rp4SqEnd_satisfiesAdemRelations⟩

/-- Non-tautology witness for `AlgebraicTopology.SatisfiesAdemRelations` on $\mathbb{F}_2^2$. -/
theorem exists_not_satisfiesAdemRelations :
    ∃ sq : ℕ → Module.End (ZMod 2) (ZMod 2 × ZMod 2), ¬ SatisfiesAdemRelations sq :=
  ⟨fun _ ↦ 0,
    fun h ↦ zero_ne_one (congrArg Prod.fst (LinearMap.congr_fun h.sq_zero (1, 0)))⟩

/-- Non-vacuity witness for `AlgebraicTopology.SatisfiesOppositeAdemRelations`. -/
theorem exists_satisfiesOppositeAdemRelations :
    ∃ sq : ℕ → Module.End (ZMod 2)
        (Module.Dual (ZMod 2) ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2))),
      SatisfiesOppositeAdemRelations sq :=
  ⟨fun a ↦ (rp4SqEnd a).dualMap, satisfiesOppositeAdemRelations_dualMap_rp4SqEnd⟩

/-- Non-tautology witness for `AlgebraicTopology.SatisfiesOppositeAdemRelations`. -/
theorem exists_not_satisfiesOppositeAdemRelations :
    ∃ sq : ℕ → Module.End (ZMod 2) ((ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2)),
      ¬ SatisfiesOppositeAdemRelations sq :=
  ⟨rp4SqEnd, not_satisfiesOppositeAdemRelations_rp4SqEnd⟩

/-- Normalized antipode sequence $\widetilde{\chi}_s : \mathbb{N} \to \mathrm{End}_R(M)$, retaining
$s_0$ in degree $0$ and applying `AlgebraicTopology.thomChi` in degrees $k \ge 1$. -/
def antipodeSq (sq : ℕ → Module.End R M) : ℕ → Module.End R M
  | 0 => sq 0
  | a + 1 => thomChi sq (a + 1)

/-- Degree-$0$ evaluation of `AlgebraicTopology.antipodeSq`. -/
@[simp, grind =]
lemma antipodeSq_zero (sq : ℕ → Module.End R M) : antipodeSq sq 0 = sq 0 :=
  rfl

/-- Positive-degree evaluation of `AlgebraicTopology.antipodeSq`. -/
@[simp, grind =]
lemma antipodeSq_succ (sq : ℕ → Module.End R M) (a : ℕ) :
    antipodeSq sq (a + 1) = thomChi sq (a + 1) :=
  rfl

/-- Whenever $s_0 = 1$, `AlgebraicTopology.antipodeSq` agrees with `AlgebraicTopology.thomChi` in
all degrees. -/
theorem antipodeSq_eq_thomChi {sq : ℕ → Module.End R M} (h0 : sq 0 = 1) (k : ℕ) :
    antipodeSq sq k = thomChi sq k := by
  cases k with
  | zero => rw [antipodeSq_zero, thomChi_zero, h0]
  | succ _ => rfl

end OppositeAdemRelations

/-! ### Part 4: Involutivity of Normalized Antipode Transport -/

section AntipodeTransportInvolutivity

variable {R M : Type*} [CommRing R] [CharP R 2] [AddCommGroup M] [Module R M]

/-- In characteristic $2$, `AlgebraicTopology.thomChi` applied to the $\theta$-transported
normalized antipode sequence recovers $1$ at $k = 0$ and `transportDualOp θ (sq k)` for
$k \ge 1$. -/
theorem thomChi_transportDualOp_antipodeSq (θ : M ≃ₗ[R] (M →ₗ[R] R))
    (sq : ℕ → Module.End R M) (k : ℕ) :
    thomChi (fun m ↦ transportDualOp θ (antipodeSq sq m)) k =
      if k = 0 then 1 else transportDualOp θ (sq k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | a
    · simp [thomChi_zero]
    simp only [Nat.succ_ne_zero, ↓reduceIte, thomChi_succ, Fin.sum_univ_succ, Fin.val_zero,
      Nat.sub_zero, thomChi_zero, mul_one, antipodeSq_succ]
    have h_sum :
        (∑ j : Fin a, transportDualOp θ (antipodeSq sq (a + 1 - (Fin.succ j).val)) *
          thomChi (fun m ↦ transportDualOp θ (antipodeSq sq m)) (Fin.succ j).val) =
        transportDualOp θ
          (∑ j : Fin a, sq (a + 1 - (Fin.succ j).val) * thomChi sq (Fin.succ j).val) := by
      rw [map_sum (transportDualOp θ)]
      refine Finset.sum_bij (fun j _ ↦ Fin.rev j)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.rev_injective h)
        (fun j _ ↦ ⟨Fin.rev j, Finset.mem_univ _, Fin.rev_rev j⟩) fun j _ ↦ ?_
      rw [ih (Fin.succ j).val (Fin.succ j).isLt]
      simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, Fin.val_rev]
      rw [(by omega : a + 1 - (j.val + 1) = a - (j.val + 1) + 1), antipodeSq_succ,
        (by omega : a + 1 - (a - (j.val + 1) + 1) = j.val + 1), ← transportDualOp_mul]
    rw [h_sum, ← map_add (transportDualOp θ)]
    exact congrArg (transportDualOp θ) (by rw [add_assoc, linearMap_add_self_eq_zero, add_zero])

/-- Double-duality involutivity: transporting `AlgebraicTopology.antipodeSq` twice across a
symmetric $R$-linear isomorphism $\theta : M \simeq_R M^*$ in characteristic $2$ recovers the
original sequence `sq`. -/
theorem transportDualOp_antipodeSq_involutive (θ : M ≃ₗ[R] (M →ₗ[R] R))
    (hsymm : ∀ x y : M, θ x y = θ y x) (sq : ℕ → Module.End R M) (k : ℕ) :
    transportDualOp θ (antipodeSq (fun m ↦ transportDualOp θ (antipodeSq sq m)) k) = sq k := by
  cases k with
  | zero => simp [antipodeSq_zero, transportDualOp_involutive_of_symm θ hsymm]
  | succ _ =>
    simp [antipodeSq_succ, thomChi_transportDualOp_antipodeSq,
      transportDualOp_involutive_of_symm θ hsymm]

end AntipodeTransportInvolutivity

end AlgebraicTopology
