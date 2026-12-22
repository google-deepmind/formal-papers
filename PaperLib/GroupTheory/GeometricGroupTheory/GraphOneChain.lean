module

public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
public import Mathlib.Data.Finsupp.Basic
public import PaperLib.GroupTheory.GeometricGroupTheory.MilnorSchwarz

/-!
# Rational Graph $1$-Chains, Boundary Maps, and $\ell^1$ / $\ell^\infty$ Norms

This module formalizes the rational $1$-chain space $C_1(X; \mathbb{Q})$ on a simple graph
`X : SimpleGraph V`, together with its oriented and unoriented supports, $\ell^1$ and $\ell^\infty$
norms, walk chains, unoriented-edge restrictions, equivariant group actions, the rational boundary
map $\partial : C_1(X; \mathbb{Q}) \to C_0(X; \mathbb{Q})$, and $0$-chain $\ell^1$ norm identities.

## Main declarations

- `SimpleGraph.RatOneChain`, `SimpleGraph.RatOneChain.signedCoeff`,
  `SimpleGraph.RatOneChain.posCoeff`, `SimpleGraph.RatOneChain.orientedSupport`,
  `SimpleGraph.RatOneChain.unorientedSupport`: skew-symmetric finitely supported rational dart
  functions (`c d.symm = -c d`) forming a `ℚ`-vector space, with positive weights and supports.
- `SimpleGraph.RatOneChain.singleDart`, `SimpleGraph.RatOneChain.walkChain`,
  `SimpleGraph.RatOneChain.restrictUnoriented`, `SimpleGraph.RatOneChain.mapIso`,
  `SimpleGraph.RatOneChain.smulChain`: elementary dart chains, walk $1$-chains, restriction to an
  unoriented edge set, isomorphism pushforward, and isometric group action on $1$-chains.
- `SimpleGraph.RatOneChain.l1Norm`, `SimpleGraph.RatOneChain.linfNorm`: $\ell^1$ and $\ell^\infty$
  norms on $C_1(X; \mathbb{Q})$, with `l1Norm_eq_half_sum_abs`, triangle inequality, scalar
  homogeneity, and `posCoeff_le_linfNorm` / `linfNorm_le_l1Norm`.
- `SimpleGraph.RatOneChain.boundary`, `SimpleGraph.zeroChainAugmentation`,
  `SimpleGraph.zeroChainL1Norm`: rational boundary map $\partial(d) = d_+ - d_-$, $0$-chain
  augmentation $\varepsilon$, $0$-chain $\ell^1$ norm, disjoint-support $\ell^1$ additivity, and
  `SimpleGraph.RatOneChain.zeroChainL1Norm_boundary_le_two_mul_l1Norm`.
-/

@[expose] public section

namespace SimpleGraph

section ZeroChains

variable {V : Type*}

/-- Rational augmentation homomorphism $\varepsilon : C_0(X; \mathbb{Q}) \to \mathbb{Q}$ summing the
coefficients of a finitely supported $0$-chain `b : V →₀ ℚ`. -/
noncomputable def zeroChainAugmentation : (V →₀ ℚ) →ₗ[ℚ] ℚ where
  toFun b := b.sum fun _ q ↦ q
  map_add' _ _ := Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)
  map_smul' _ _ := by
    dsimp only [RingHom.id_apply]; rw [Finsupp.sum_smul_index' (fun _ ↦ rfl)]
    simp only [smul_eq_mul, Finsupp.sum, Finset.mul_sum]

lemma zeroChainAugmentation_def (b : V →₀ ℚ) :
    zeroChainAugmentation b = b.sum fun _ q ↦ q := rfl

@[grind =] lemma zeroChainAugmentation_apply (b : V →₀ ℚ) :
    zeroChainAugmentation b = ∑ v ∈ b.support, b v := rfl

@[simp, grind =] lemma zeroChainAugmentation_single (v : V) (q : ℚ) :
    zeroChainAugmentation (Finsupp.single v q) = q := by
  rw [zeroChainAugmentation_def, Finsupp.sum_single_index rfl]

/-- Real-valued $\ell^1$ norm $\|b\|_1 = \sum_{v \in \mathrm{supp}(b)} |b(v)|$ of a rational
$0$-chain `b : V →₀ ℚ`. -/
noncomputable def zeroChainL1Norm (b : V →₀ ℚ) : ℝ := b.sum fun _ q ↦ |(q : ℝ)|

lemma zeroChainL1Norm_def (b : V →₀ ℚ) : zeroChainL1Norm b = b.sum fun _ q ↦ |(q : ℝ)| := rfl

lemma zeroChainL1Norm_eq_sum_of_subset (b : V →₀ ℚ) {s : Finset V} (hs : b.support ⊆ s) :
    zeroChainL1Norm b = ∑ v ∈ s, |(b v : ℝ)| := by
  rw [zeroChainL1Norm_def, Finsupp.sum_of_support_subset b hs _ (fun _ _ ↦ by simp)]

@[simp, grind =] lemma zeroChainL1Norm_zero : zeroChainL1Norm (0 : V →₀ ℚ) = 0 := by
  simp [zeroChainL1Norm_def]

/-- Nonnegativity of `SimpleGraph.zeroChainL1Norm`. -/
theorem zeroChainL1Norm_nonneg (b : V →₀ ℚ) : 0 ≤ zeroChainL1Norm b :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp, grind =] lemma zeroChainL1Norm_neg (b : V →₀ ℚ) :
    zeroChainL1Norm (-b) = zeroChainL1Norm b := by
  classical
  have hsub : (-b).support ⊆ b.support := by simp
  rw [zeroChainL1Norm_eq_sum_of_subset (-b) hsub,
    zeroChainL1Norm_eq_sum_of_subset b Finset.Subset.rfl]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

@[simp, grind =] lemma zeroChainL1Norm_single (v : V) (q : ℚ) :
    zeroChainL1Norm (Finsupp.single v q) = |(q : ℝ)| := by
  rw [zeroChainL1Norm_def, Finsupp.sum_single_index (by simp)]

/-- Triangle inequality for `SimpleGraph.zeroChainL1Norm`. -/
theorem zeroChainL1Norm_add_le (b₁ b₂ : V →₀ ℚ) :
    zeroChainL1Norm (b₁ + b₂) ≤ zeroChainL1Norm b₁ + zeroChainL1Norm b₂ := by
  classical
  rw [zeroChainL1Norm_eq_sum_of_subset _ Finsupp.support_add,
    zeroChainL1Norm_eq_sum_of_subset b₁ Finset.subset_union_left,
    zeroChainL1Norm_eq_sum_of_subset b₂ Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v _ ↦ by
    simpa only [add_apply, Rat.cast_add] using abs_add_le (b₁ v : ℝ) (b₂ v : ℝ)

/-- Augmentation lower bound `(zeroChainAugmentation b : ℝ) ≤ zeroChainL1Norm b`. -/
theorem zeroChainAugmentation_le_zeroChainL1Norm (b : V →₀ ℚ) :
    (zeroChainAugmentation b : ℝ) ≤ zeroChainL1Norm b := by
  rw [zeroChainAugmentation_apply, Rat.cast_sum, zeroChainL1Norm_def, Finsupp.sum]
  exact Finset.sum_le_sum fun v _ ↦ le_abs_self (b v : ℝ)

/-- Exact $\ell^1$ additivity of `SimpleGraph.zeroChainL1Norm` for $0$-chains with disjoint
supports. -/
theorem zeroChainL1Norm_add_of_disjoint {b₁ b₂ : V →₀ ℚ}
    (hdisj : Disjoint b₁.support b₂.support) :
    zeroChainL1Norm (b₁ + b₂) = zeroChainL1Norm b₁ + zeroChainL1Norm b₂ := by
  classical
  rw [zeroChainL1Norm_eq_sum_of_subset (b₁ + b₂) Finsupp.support_add,
    Finset.sum_union hdisj, zeroChainL1Norm_def, Finsupp.sum, zeroChainL1Norm_def, Finsupp.sum]
  congr 1
  · exact Finset.sum_congr rfl fun v hv ↦ by
      simp [Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hdisj hv)]
  · exact Finset.sum_congr rfl fun v hv ↦ by
      simp [Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hdisj hv)]

/-- Exact $\ell^1$ additivity for differences of $0$-chains with disjoint supports. -/
theorem zeroChainL1Norm_sub_of_disjoint {b₁ b₂ : V →₀ ℚ}
    (hdisj : Disjoint b₁.support b₂.support) :
    zeroChainL1Norm (b₁ - b₂) = zeroChainL1Norm b₁ + zeroChainL1Norm b₂ := by
  rw [sub_eq_add_neg, zeroChainL1Norm_add_of_disjoint (by simpa using hdisj), zeroChainL1Norm_neg]

end ZeroChains

section RatOneChain

variable {V W : Type*}

/-- Rational $1$-chains $C_1(X; \mathbb{Q})$ on a simple graph `X : SimpleGraph V`, realized as
skew-symmetric finitely supported functions `c : X.Dart →₀ ℚ` satisfying `c d.symm = -c d` for all
darts `d : X.Dart`. -/
def RatOneChain (X : SimpleGraph V) : Type _ :=
  { c : X.Dart →₀ ℚ // ∀ d : X.Dart, c d.symm = -c d }

namespace RatOneChain

variable {X : SimpleGraph V}

/-- Signed rational coefficient $a_d \in \mathbb{Q}$ of a $1$-chain `a` at an oriented dart `d`. -/
def signedCoeff (a : X.RatOneChain) (d : X.Dart) : ℚ := a.val d

lemma signedCoeff_def (a : X.RatOneChain) (d : X.Dart) : a.signedCoeff d = a.val d := rfl

@[simp, grind =] theorem signedCoeff_symm (a : X.RatOneChain) (d : X.Dart) :
    a.signedCoeff d.symm = -a.signedCoeff d := a.property d

/-- Extensionality of rational $1$-chains via `signedCoeff`. -/
@[ext] theorem ext {a b : X.RatOneChain} (h : ∀ d : X.Dart, a.signedCoeff d = b.signedCoeff d) :
    a = b := Subtype.ext (Finsupp.ext h)

/-- Zero rational $1$-chain on `X`. -/
noncomputable instance instZero : Zero X.RatOneChain := ⟨⟨0, fun _ ↦ by simp⟩⟩

/-- Inhabited instance on `X.RatOneChain` via `0`. -/
noncomputable instance instInhabited : Inhabited X.RatOneChain := ⟨0⟩

/-- Addition of rational $1$-chains on `X`. -/
noncomputable instance instAdd : Add X.RatOneChain :=
  ⟨fun a b ↦ ⟨a.val + b.val, fun d ↦ by simp [a.property d, b.property d, add_comm]⟩⟩

/-- Negation of rational $1$-chains on `X`. -/
noncomputable instance instNeg : Neg X.RatOneChain :=
    ⟨fun a ↦ ⟨-a.val, fun d ↦ by simp [a.property d]⟩⟩

/-- Subtraction of rational $1$-chains on `X`. -/
noncomputable instance instSub : Sub X.RatOneChain :=
  ⟨fun a b ↦ ⟨a.val -
      b.val, fun d ↦ by simp [a.property d, b.property d, sub_eq_add_neg, add_comm]⟩⟩

/-- Natural-number scalar multiplication on `X.RatOneChain`. -/
noncomputable instance instSMulNat : SMul ℕ X.RatOneChain :=
  ⟨fun n a ↦ ⟨n • a.val, fun d ↦ by simp [a.property d]⟩⟩

/-- Integer scalar multiplication on `X.RatOneChain`. -/
noncomputable instance instSMulInt : SMul ℤ X.RatOneChain :=
  ⟨fun z a ↦ ⟨z • a.val, fun d ↦ by simp [a.property d]⟩⟩

/-- Rational scalar multiplication on `X.RatOneChain`. -/
noncomputable instance instSMulRat : SMul ℚ X.RatOneChain :=
  ⟨fun q a ↦ ⟨q • a.val, fun d ↦ by simp [a.property d]⟩⟩

@[simp, grind =] lemma val_zero : (0 : X.RatOneChain).val = 0 := rfl

@[simp, grind =] lemma val_add (a b : X.RatOneChain) : (a + b).val = a.val + b.val := rfl

@[simp, grind =] lemma val_neg (a : X.RatOneChain) : (-a).val = -a.val := rfl

@[simp, grind =] lemma val_sub (a b : X.RatOneChain) : (a - b).val = a.val - b.val := rfl

@[simp, grind =] lemma val_nsmul (n : ℕ) (a : X.RatOneChain) : (n • a).val = n • a.val := rfl

@[simp, grind =] lemma val_zsmul (z : ℤ) (a : X.RatOneChain) : (z • a).val = z • a.val := rfl

@[simp, grind =] lemma val_smul (q : ℚ) (a : X.RatOneChain) : (q • a).val = q • a.val := rfl

/-- Abelian group structure on `X.RatOneChain`. -/
noncomputable instance instAddCommGroup : AddCommGroup X.RatOneChain :=
  Subtype.coe_injective.addCommGroup Subtype.val val_zero val_add val_neg val_sub
    (fun a n ↦ val_nsmul n a) (fun a z ↦ val_zsmul z a)

/-- `ℚ`-vector space structure on `X.RatOneChain`. -/
noncomputable instance instModuleRat : Module ℚ X.RatOneChain :=
  Subtype.coe_injective.module ℚ
    { toFun := Subtype.val, map_zero' := val_zero, map_add' := val_add } val_smul

@[simp, grind =] lemma signedCoeff_zero (d : X.Dart) : (0 : X.RatOneChain).signedCoeff d = 0 := rfl

@[simp, grind =] lemma signedCoeff_add (a b : X.RatOneChain) (d : X.Dart) :
    (a + b).signedCoeff d = a.signedCoeff d + b.signedCoeff d := rfl

@[simp, grind =] lemma signedCoeff_neg (a : X.RatOneChain) (d : X.Dart) :
    (-a).signedCoeff d = -a.signedCoeff d := rfl

@[simp, grind =] lemma signedCoeff_sub (a b : X.RatOneChain) (d : X.Dart) :
    (a - b).signedCoeff d = a.signedCoeff d - b.signedCoeff d := rfl

@[simp, grind =] lemma signedCoeff_smul (q : ℚ) (a : X.RatOneChain) (d : X.Dart) :
    (q • a).signedCoeff d = q * a.signedCoeff d := rfl

lemma signedCoeff_sum {ι : Type*} (s : Finset ι) (f : ι → X.RatOneChain) (d : X.Dart) :
    (∑ i ∈ s, f i).signedCoeff d = ∑ i ∈ s, (f i).signedCoeff d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

/-- Nonnegative coefficient `max (a.signedCoeff d) 0` on an oriented dart `d`. -/
def posCoeff (a : X.RatOneChain) (d : X.Dart) : ℚ := max (a.signedCoeff d) 0

lemma posCoeff_def (a : X.RatOneChain) (d : X.Dart) : a.posCoeff d = max (a.signedCoeff d) 0 := rfl

/-- Nonnegativity of `posCoeff`. -/
theorem posCoeff_nonneg (a : X.RatOneChain) (d : X.Dart) : 0 ≤ a.posCoeff d := le_max_right _ _

@[simp, grind =] lemma posCoeff_zero (d : X.Dart) : (0 : X.RatOneChain).posCoeff d = 0 := by
  simp [posCoeff_def]

/-- Reversing a $1$-chain swaps positive coefficients across opposite darts. -/
@[simp, grind =] theorem posCoeff_neg_symm (a : X.RatOneChain) (d : X.Dart) :
    (-a).posCoeff d.symm = a.posCoeff d := by simp [posCoeff_def]

/-- Oriented support $\mathrm{supp}(a) = \{ d \in X^1 \mid a_d > 0 \}$ of a rational $1$-chain. -/
noncomputable def orientedSupport (a : X.RatOneChain) : Finset X.Dart :=
  a.val.support.filter fun d ↦ 0 < a.signedCoeff d

lemma orientedSupport_def (a : X.RatOneChain) :
    a.orientedSupport = a.val.support.filter fun d ↦ 0 < a.signedCoeff d := rfl

/-- Membership in `a.orientedSupport` holds iff `0 < a.signedCoeff d`. -/
@[simp, grind =] theorem mem_orientedSupport_iff {a : X.RatOneChain} {d : X.Dart} :
    d ∈ a.orientedSupport ↔ 0 < a.signedCoeff d := by
  rw [orientedSupport_def, Finset.mem_filter, Finsupp.mem_support_iff, ← signedCoeff_def]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.ne', h⟩⟩

/-- On `a.orientedSupport`, `posCoeff` agrees with `signedCoeff`. -/
theorem posCoeff_eq_signedCoeff_of_mem_orientedSupport {a : X.RatOneChain} {d : X.Dart}
    (hd : d ∈ a.orientedSupport) : a.posCoeff d = a.signedCoeff d :=
  max_eq_left (mem_orientedSupport_iff.mp hd).le

/-- Outside `a.orientedSupport`, `posCoeff` is `0`. -/
theorem posCoeff_eq_zero_of_notMem_orientedSupport {a : X.RatOneChain} {d : X.Dart}
    (hd : d ∉ a.orientedSupport) : a.posCoeff d = 0 :=
  max_eq_right (le_of_not_gt (mem_orientedSupport_iff.not.mp hd))

/-- If `d ∈ a.orientedSupport`, then the opposite dart `d.symm` is not in `a.orientedSupport`. -/
theorem symm_notMem_orientedSupport {a : X.RatOneChain} {d : X.Dart}
    (hd : d ∈ a.orientedSupport) : d.symm ∉ a.orientedSupport := by
  rw [mem_orientedSupport_iff, signedCoeff_symm]; linarith [mem_orientedSupport_iff.mp hd]

@[simp, grind =] lemma orientedSupport_zero : (0 : X.RatOneChain).orientedSupport = ∅ := by
  ext d; simp

/-- Oriented support of `-a` is the image of `a.orientedSupport` under `Dart.symm`. -/
theorem orientedSupport_neg (a : X.RatOneChain) :
    (-a).orientedSupport = a.orientedSupport.map ⟨Dart.symm, Dart.symm_involutive.injective⟩ := by
  ext d
  simp only [mem_orientedSupport_iff, signedCoeff_neg, Finset.mem_map, Function.Embedding.coeFn_mk]
  refine ⟨fun hd ↦ ⟨d.symm, ?_, d.symm_symm⟩, ?_⟩
  · rw [signedCoeff_symm]; linarith
  · rintro ⟨d', hd', rfl⟩; rw [signedCoeff_symm]; linarith

/-- Unoriented support $|\mathrm{supp}(a)| \subseteq \mathrm{Sym}^2(V)$ consisting of all
unoriented edges carrying nonzero weight in `a`. -/
noncomputable def unorientedSupport (a : X.RatOneChain) : Finset (Sym2 V) := by
  classical exact a.orientedSupport.image Dart.edge

lemma unorientedSupport_def (a : X.RatOneChain) [DecidableEq (Sym2 V)] :
    a.unorientedSupport = a.orientedSupport.image Dart.edge := by
  unfold unorientedSupport; congr!

/-- An unoriented pair `e : Sym2 V` belongs to `a.unorientedSupport` iff `e = d.edge` for some
dart `d` with `a.signedCoeff d ≠ 0`. -/
@[simp, grind =] theorem mem_unorientedSupport_iff {a : X.RatOneChain} {e : Sym2 V} :
    e ∈ a.unorientedSupport ↔ ∃ d : X.Dart, d.edge = e ∧ a.signedCoeff d ≠ 0 := by
  classical
  rw [unorientedSupport_def, Finset.mem_image]
  refine ⟨fun ⟨d, hd, hde⟩ ↦ ⟨d, hde, (mem_orientedSupport_iff.mp hd).ne'⟩, ?_⟩
  rintro ⟨d, rfl, hne⟩
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · exact ⟨d.symm, mem_orientedSupport_iff.mpr (by rw [signedCoeff_symm]; linarith), d.edge_symm⟩
  · exact ⟨d, mem_orientedSupport_iff.mpr hpos, rfl⟩

/-- Every edge in `a.unorientedSupport` belongs to `X.edgeSet`. -/
theorem unorientedSupport_subset_edgeSet (a : X.RatOneChain) :
    (a.unorientedSupport : Set (Sym2 V)) ⊆ X.edgeSet := by
  rintro e he
  obtain ⟨d, rfl, -⟩ := mem_unorientedSupport_iff.mp (Finset.mem_coe.mp he)
  exact d.edge_mem

@[grind =] theorem dart_edge_mem_unorientedSupport_iff {a : X.RatOneChain} {d : X.Dart} :
    d.edge ∈ a.unorientedSupport ↔ a.signedCoeff d ≠ 0 := by
  rw [mem_unorientedSupport_iff]
  refine ⟨fun ⟨d', heq, hne⟩ ↦ ?_, fun hne ↦ ⟨d, rfl, hne⟩⟩
  rcases (dart_edge_eq_iff d' d).mp heq with rfl | rfl
  · exact hne
  · rwa [signedCoeff_symm, neg_ne_zero] at hne

/-- Bijection between `orientedSupport` and `unorientedSupport` via `Dart.edge`. -/
theorem card_unorientedSupport_eq_card_orientedSupport (a : X.RatOneChain) :
    a.unorientedSupport.card = a.orientedSupport.card := by
  classical
  rw [unorientedSupport_def]
  refine Finset.card_image_of_injOn fun d₁ hd₁ d₂ hd₂ heq ↦ ?_
  rcases (dart_edge_eq_iff d₁ d₂).mp heq with h | h
  · exact h
  · subst h; exact (symm_notMem_orientedSupport hd₂ hd₁).elim

@[simp, grind =] lemma unorientedSupport_zero : (0 : X.RatOneChain).unorientedSupport = ∅ := by
  ext e; simp

@[simp, grind =] lemma unorientedSupport_neg (a : X.RatOneChain) :
    (-a).unorientedSupport = a.unorientedSupport := by ext e; simp

lemma unorientedSupport_add_subset [DecidableEq (Sym2 V)] (a b : X.RatOneChain) :
    (a + b).unorientedSupport ⊆ a.unorientedSupport ∪ b.unorientedSupport := by
  intro e he; rw [Finset.mem_union]
  obtain ⟨d, rfl, hne⟩ := mem_unorientedSupport_iff.mp he
  rw [signedCoeff_add] at hne; by_contra hnot; push Not at hnot
  rw [dart_edge_mem_unorientedSupport_iff, not_not,
    dart_edge_mem_unorientedSupport_iff, not_not] at hnot
  exact hne (by simp [hnot.1, hnot.2])

/-- Elementary rational $1$-chain `singleDart d` representing the oriented edge `d` with weight `1`
(and `-1` on `d.symm`). -/
noncomputable def singleDart (d : X.Dart) : X.RatOneChain :=
  ⟨Finsupp.single d 1 - Finsupp.single d.symm 1, fun d' ↦ by
    classical
    simp only [FunLike.coe_sub, Pi.sub_apply, Finsupp.single_apply]
    have h1 : (d'.symm = d) ↔ (d' = d.symm) :=
      ⟨fun h ↦ by rw [← h, Dart.symm_symm], fun h ↦ by rw [h, Dart.symm_symm]⟩
    have h2 : (d'.symm = d.symm) ↔ (d' = d) := Dart.symm_involutive.injective.eq_iff
    simp only [h1, h2]; split_ifs <;> ring⟩

lemma singleDart_def (d : X.Dart) :
    (singleDart d).val = Finsupp.single d 1 - Finsupp.single d.symm 1 := rfl

@[simp, grind =] theorem signedCoeff_singleDart_self (d : X.Dart) :
    (singleDart d).signedCoeff d = 1 := by
  classical simp [signedCoeff_def, singleDart_def, d.symm_ne]

@[grind =] theorem signedCoeff_singleDart_symm (d : X.Dart) :
    (singleDart d).signedCoeff d.symm = -1 := by
  rw [signedCoeff_symm, signedCoeff_singleDart_self]

/-- Off the underlying edge `d.edge`, `singleDart d` has zero signed coefficient. -/
theorem signedCoeff_singleDart_of_edge_ne {d d' : X.Dart} (h : d'.edge ≠ d.edge) :
    (singleDart d).signedCoeff d' = 0 := by
  classical
  have h1 : d ≠ d' := fun heq ↦ h (heq ▸ rfl)
  have h2 : d.symm ≠ d' := fun heq ↦ h (by rw [← heq, Dart.edge_symm])
  simp [signedCoeff_def, singleDart_def, h1, h2]

@[simp, grind =] theorem singleDart_symm (d : X.Dart) : singleDart d.symm = -singleDart d := by
  ext d'; classical simp [signedCoeff_def, singleDart_def, sub_eq_add_neg, add_comm]

@[simp, grind =] theorem orientedSupport_singleDart (d : X.Dart) :
    (singleDart d).orientedSupport = {d} := by
  ext d'; rw [mem_orientedSupport_iff, Finset.mem_singleton]
  refine ⟨fun hpos ↦ ?_, fun h ↦ by subst h; simp⟩
  by_cases he : d'.edge = d.edge
  · rcases (dart_edge_eq_iff d' d).mp he with rfl | rfl
    · rfl
    · rw [signedCoeff_singleDart_symm] at hpos; norm_num at hpos
  · rw [signedCoeff_singleDart_of_edge_ne he] at hpos; norm_num at hpos

@[simp, grind =] theorem unorientedSupport_singleDart (d : X.Dart) :
    (singleDart d).unorientedSupport = {d.edge} := by classical simp [unorientedSupport_def]

/-- Every rational $1$-chain decomposes over its oriented support `a.orientedSupport`. -/
theorem eq_sum_orientedSupport_singleDart (a : X.RatOneChain) :
    a = ∑ d ∈ a.orientedSupport, a.posCoeff d • singleDart d := by
  ext d'; rw [signedCoeff_sum]
  by_cases h0 : a.signedCoeff d' = 0
  · rw [h0]; symm; refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hne : d'.edge ≠ d.edge := fun heq ↦ dart_edge_mem_unorientedSupport_iff.mp
      (mem_unorientedSupport_iff.mpr ⟨d, heq.symm, (mem_orientedSupport_iff.mp hd).ne'⟩) h0
    rw [signedCoeff_smul, signedCoeff_singleDart_of_edge_ne hne, mul_zero]
  · rcases lt_or_gt_of_ne h0 with hneg | hpos
    · have hmem : d'.symm ∈ a.orientedSupport := by
        rw [mem_orientedSupport_iff, signedCoeff_symm]; linarith
      rw [Finset.sum_eq_single d'.symm]
      · rw [signedCoeff_smul, posCoeff_eq_signedCoeff_of_mem_orientedSupport hmem,
          signedCoeff_symm]
        have hsd : (singleDart d'.symm).signedCoeff d' = -1 := by simp
        rw [hsd]; ring
      · intro d hd hne_symm
        have hedge : d'.edge ≠ d.edge := fun heq ↦ by
          rcases (dart_edge_eq_iff d' d).mp heq with rfl | hsymm
          · linarith [mem_orientedSupport_iff.mp hd]
          · exact hne_symm (hsymm ▸ d.symm_symm.symm)
        rw [signedCoeff_smul, signedCoeff_singleDart_of_edge_ne hedge, mul_zero]
      · exact fun hnot ↦ (hnot hmem).elim
    · have hmem : d' ∈ a.orientedSupport := mem_orientedSupport_iff.mpr hpos
      rw [Finset.sum_eq_single d']
      · rw [signedCoeff_smul, posCoeff_eq_signedCoeff_of_mem_orientedSupport hmem,
          signedCoeff_singleDart_self, mul_one]
      · intro d hd hne
        have hedge : d'.edge ≠ d.edge := fun heq ↦ by
          rcases (dart_edge_eq_iff d' d).mp heq with rfl | hsymm
          · exact hne rfl
          · exact symm_notMem_orientedSupport hd (hsymm ▸ hmem)
        rw [signedCoeff_smul, signedCoeff_singleDart_of_edge_ne hedge, mul_zero]
      · exact fun hnot ↦ (hnot hmem).elim

/-- Rational $1$-chain associated to a walk `p : X.Walk u v`, summing `singleDart` along `p.darts`.
-/
noncomputable def walkChain {u v : V} (p : X.Walk u v) : X.RatOneChain :=
  (p.darts.map singleDart).sum

lemma walkChain_def {u v : V} (p : X.Walk u v) : walkChain p = (p.darts.map singleDart).sum := rfl

@[simp, grind =] theorem walkChain_nil (u : V) : walkChain (Walk.nil : X.Walk u u) = 0 := rfl

@[simp, grind =] theorem walkChain_cons {u v w : V} (h : X.Adj u v) (p : X.Walk v w) :
    walkChain (Walk.cons h p) = singleDart ⟨(u, v), h⟩ + walkChain p := rfl

@[simp] theorem walkChain_copy {u v u' v' : V} (p : X.Walk u v) (hu : u = u') (hv : v = v') :
    walkChain (p.copy hu hv) = walkChain p := by subst hu hv; rfl

@[simp, grind =] theorem walkChain_append {u v w : V} (p : X.Walk u v) (q : X.Walk v w) :
    walkChain (p.append q) = walkChain p + walkChain q := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih, add_assoc]

@[simp, grind =] theorem walkChain_reverse {u v : V} (p : X.Walk u v) :
    walkChain p.reverse = -walkChain p := by
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
    rw [Walk.reverse_cons, walkChain_append, walkChain_cons, ih, walkChain_cons, walkChain_nil,
      add_zero]
    have hsymm : singleDart ⟨(w, u), h.symm⟩ = -singleDart ⟨(u, w), h⟩ :=
      singleDart_symm ⟨(u, w), h⟩
    rw [hsymm]; abel

/-- Every unoriented edge in the support of `walkChain p` is traversed by `p` (`∈ p.edges`). -/
theorem unorientedSupport_walkChain_subset {u v : V} (p : X.Walk u v) :
    ((walkChain p).unorientedSupport : Set (Sym2 V)) ⊆ { e : Sym2 V | e ∈ p.edges } := by
  classical
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
    intro e he; rw [walkChain_cons] at he
    have hsub := unorientedSupport_add_subset (singleDart ⟨(u, w), h⟩) (walkChain p) he
    rw [Finset.mem_union, unorientedSupport_singleDart, Finset.mem_singleton] at hsub
    rcases hsub with rfl | hp
    · simp
    · exact List.mem_cons_of_mem _ (ih hp)

/-- Restriction $a|_E$ of a rational $1$-chain `a` to a set `E : Set (Sym2 V)` of unoriented edges.
-/
noncomputable def restrictUnoriented (a : X.RatOneChain) (E : Set (Sym2 V)) : X.RatOneChain := by
  classical
  exact ⟨a.val.filter fun d ↦ d.edge ∈ E, fun d ↦ by
    simp only [Finsupp.filter_apply, Dart.edge_symm]; split_ifs with h
    · exact a.property d
    · simp⟩

lemma signedCoeff_restrictUnoriented (a : X.RatOneChain) (E : Set (Sym2 V)) [DecidablePred (· ∈ E)]
    (d : X.Dart) :
    (a.restrictUnoriented E).signedCoeff d = if d.edge ∈ E then a.signedCoeff d else 0 := by
  unfold restrictUnoriented signedCoeff; simp only [Finsupp.filter_apply]; split_ifs <;> rfl

lemma posCoeff_restrictUnoriented (a : X.RatOneChain) (E : Set (Sym2 V)) [DecidablePred (· ∈ E)]
    (d : X.Dart) :
    (a.restrictUnoriented E).posCoeff d = if d.edge ∈ E then a.posCoeff d else 0 := by
  rw [posCoeff_def, signedCoeff_restrictUnoriented]; split_ifs <;> simp [posCoeff_def]

@[simp, grind =] theorem posCoeff_restrictUnoriented_of_mem {a : X.RatOneChain} {E : Set (Sym2 V)}
    {d : X.Dart} (hd : d.edge ∈ E) :
    (a.restrictUnoriented E).posCoeff d = a.posCoeff d := by
  classical rw [posCoeff_restrictUnoriented]; simp [hd]

@[grind =] theorem mem_orientedSupport_restrictUnoriented_iff {a : X.RatOneChain}
    {E : Set (Sym2 V)} {d : X.Dart} :
    d ∈ (a.restrictUnoriented E).orientedSupport ↔ d ∈ a.orientedSupport ∧ d.edge ∈ E := by
  classical
  rw [mem_orientedSupport_iff, signedCoeff_restrictUnoriented, mem_orientedSupport_iff]
  split_ifs with h <;> simp [h]

@[grind =] theorem mem_unorientedSupport_restrictUnoriented_iff {a : X.RatOneChain}
    {E : Set (Sym2 V)} {e : Sym2 V} :
    e ∈ (a.restrictUnoriented E).unorientedSupport ↔ e ∈ a.unorientedSupport ∧ e ∈ E := by
  classical
  simp only [mem_unorientedSupport_iff, signedCoeff_restrictUnoriented]
  refine ⟨?_, ?_⟩
  · rintro ⟨d, rfl, hne⟩
    by_cases he : d.edge ∈ E
    · simp only [he, ↓reduceIte] at hne; exact ⟨⟨d, rfl, hne⟩, he⟩
    · simp [he] at hne
  · rintro ⟨⟨d, rfl, hne⟩, he⟩; exact ⟨d, rfl, by simp [he, hne]⟩

@[simp, grind =] theorem restrictUnoriented_univ (a : X.RatOneChain) :
    a.restrictUnoriented Set.univ = a := by ext d; simp [signedCoeff_restrictUnoriented]

@[simp, grind =] theorem restrictUnoriented_empty (a : X.RatOneChain) :
    a.restrictUnoriented ∅ = 0 := by ext d; simp [signedCoeff_restrictUnoriented]

/-- Additivity of `restrictUnoriented` over disjoint unoriented edge sets. -/
theorem restrictUnoriented_union_of_disjoint (a : X.RatOneChain) {E₁ E₂ : Set (Sym2 V)}
    (hdisj : Disjoint E₁ E₂) :
    a.restrictUnoriented (E₁ ∪ E₂) = a.restrictUnoriented E₁ + a.restrictUnoriented E₂ := by
  classical
  ext d; simp only [signedCoeff_add, signedCoeff_restrictUnoriented, Set.mem_union]
  by_cases h1 : d.edge ∈ E₁
  · simp [h1, Set.disjoint_left.mp hdisj h1]
  · simp [h1]

/-- Restricting `a` to a superset of `a.unorientedSupport` leaves `a` unchanged. -/
theorem restrictUnoriented_eq_self_of_subset {a : X.RatOneChain} {E : Set (Sym2 V)}
    (hsub : (a.unorientedSupport : Set (Sym2 V)) ⊆ E) : a.restrictUnoriented E = a := by
  classical
  ext d; rw [signedCoeff_restrictUnoriented]; split_ifs with he
  · rfl
  · symm; by_contra hne; exact he (hsub (dart_edge_mem_unorientedSupport_iff.mpr hne))

/-! ### Graph Isomorphism Pushforward and Group Actions on $1$-Chains -/

/-- Pushforward of rational $1$-chains along a graph isomorphism `f : X ≃g Y`. -/
noncomputable def mapIso {Y : SimpleGraph W} (f : X ≃g Y) (a : X.RatOneChain) : Y.RatOneChain :=
  ⟨Finsupp.equivMapDomain
    { toFun := f.toHom.mapDart, invFun := f.symm.toHom.mapDart
      left_inv := fun d ↦ by ext <;> simp, right_inv := fun d ↦ by ext <;> simp } a.val,
    fun d ↦ by
      change a.val (f.symm.toHom.mapDart d.symm) = -a.val (f.symm.toHom.mapDart d)
      have hsymm : f.symm.toHom.mapDart d.symm = (f.symm.toHom.mapDart d).symm := by ext <;> rfl
      rw [hsymm, a.property]⟩

@[simp, grind =] theorem signedCoeff_mapIso {Y : SimpleGraph W} (f : X ≃g Y) (a : X.RatOneChain)
    (d : Y.Dart) : (a.mapIso f).signedCoeff d = a.signedCoeff (f.symm.toHom.mapDart d) := rfl

@[grind =] theorem signedCoeff_mapIso_mapDart {Y : SimpleGraph W} (f : X ≃g Y)
    (a : X.RatOneChain) (d : X.Dart) :
    (a.mapIso f).signedCoeff (f.toHom.mapDart d) = a.signedCoeff d := by
  rw [signedCoeff_mapIso]; congr 1; ext <;> simp

@[simp, grind =] theorem mapIso_refl (a : X.RatOneChain) : a.mapIso Iso.refl = a := by ext _; rfl

/-- Functoriality of `mapIso` under composition of graph isomorphisms. -/
theorem mapIso_trans {Y : SimpleGraph W} {U : Type*} {Z : SimpleGraph U}
    (f : X ≃g Y) (g : Y ≃g Z) (a : X.RatOneChain) :
    (a.mapIso f).mapIso g = a.mapIso (f.trans g) := by ext _; rfl

@[simp, grind =] theorem mapIso_zero {Y : SimpleGraph W} (f : X ≃g Y) :
    (0 : X.RatOneChain).mapIso f = 0 := by ext _; rfl

@[simp, grind =] theorem mapIso_add {Y : SimpleGraph W} (f : X ≃g Y) (a b : X.RatOneChain) :
    (a + b).mapIso f = a.mapIso f + b.mapIso f := by ext _; rfl

@[simp, grind =] theorem mapIso_neg {Y : SimpleGraph W} (f : X ≃g Y) (a : X.RatOneChain) :
    (-a).mapIso f = -(a.mapIso f) := by ext _; rfl

@[simp, grind =] theorem mapIso_smul {Y : SimpleGraph W} (f : X ≃g Y) (q : ℚ)
    (a : X.RatOneChain) : (q • a).mapIso f = q • a.mapIso f := by ext _; rfl

lemma mapIso_sum {Y : SimpleGraph W} {ι : Type*} (f : X ≃g Y) (s : Finset ι)
    (g : ι → X.RatOneChain) : (∑ i ∈ s, g i).mapIso f = ∑ i ∈ s, (g i).mapIso f := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

@[simp, grind =] theorem mapIso_singleDart {Y : SimpleGraph W} (f : X ≃g Y) (d : X.Dart) :
    (singleDart d).mapIso f = singleDart (f.toHom.mapDart d) := by
  ext d'; rw [signedCoeff_mapIso]
  by_cases he : (f.symm.toHom.mapDart d').edge = d.edge
  · rcases (dart_edge_eq_iff _ _).mp he with h | h
    · have hd' : d' = f.toHom.mapDart d := by
        calc d' = f.toHom.mapDart (f.symm.toHom.mapDart d') := by ext <;> simp
          _ = f.toHom.mapDart d := congrArg f.toHom.mapDart h
      rw [h, hd', signedCoeff_singleDart_self, signedCoeff_singleDart_self]
    · have hd' : d' = (f.toHom.mapDart d).symm := by
        calc d' = f.toHom.mapDart (f.symm.toHom.mapDart d') := by ext <;> simp
          _ = f.toHom.mapDart d.symm := congrArg f.toHom.mapDart h
          _ = (f.toHom.mapDart d).symm := by ext <;> rfl
      rw [h, hd', signedCoeff_singleDart_symm, signedCoeff_singleDart_symm]
  · rw [signedCoeff_singleDart_of_edge_ne he]; symm
    refine signedCoeff_singleDart_of_edge_ne fun h' ↦ he ?_
    rcases (dart_edge_eq_iff _ _).mp h' with h | h
    · subst h; have h1 : f.symm.toHom.mapDart (f.toHom.mapDart d) = d := by ext <;> simp
      rw [h1]
    · subst h; have h1 : f.symm.toHom.mapDart (f.toHom.mapDart d).symm = d.symm := by ext <;> simp
      rw [h1, Dart.edge_symm]

@[simp, grind =] theorem mapIso_walkChain {Y : SimpleGraph W} (f : X ≃g Y) {u v : V}
    (p : X.Walk u v) : (walkChain p).mapIso f = walkChain (p.map f.toHom) := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [Walk.map_cons, walkChain_cons, mapIso_add, mapIso_singleDart, ih, walkChain_cons]; rfl

/-- Isometric group action $g \cdot a$ of `g : G` on a rational $1$-chain `a : X.RatOneChain`. -/
noncomputable def smulChain {G : Type*} [Group G] [MulAction G V] [X.IsIsometricAction G]
    (g : G) (a : X.RatOneChain) : X.RatOneChain := a.mapIso (X.mulActionIso g)

section SmulChainAPI
variable {G : Type*} [Group G] [MulAction G V] [X.IsIsometricAction G]
lemma smulChain_def (g : G) (a : X.RatOneChain) : smulChain g a = a.mapIso (X.mulActionIso g) := rfl

@[simp, grind =] theorem signedCoeff_smulChain (g : G) (a : X.RatOneChain) (d : X.Dart) :
    (smulChain g a).signedCoeff d = a.signedCoeff ((X.mulActionIso g⁻¹).toHom.mapDart d) := by
  simp [smulChain_def]

@[simp, grind =] theorem smulChain_one (a : X.RatOneChain) : smulChain (1 : G) a = a := by
  simp [smulChain_def]

@[simp, grind =] theorem smulChain_mul (g h : G) (a : X.RatOneChain) :
    smulChain (g * h) a = smulChain g (smulChain h a) := by
  rw [smulChain_def, smulChain_def, smulChain_def, mapIso_trans, mulActionIso_mul]

@[simp, grind =] theorem smulChain_zero (g : G) : smulChain g (0 : X.RatOneChain) = 0 := by
  simp [smulChain_def]

@[simp, grind =] theorem smulChain_add (g : G) (a b : X.RatOneChain) :
    smulChain g (a + b) = smulChain g a + smulChain g b := by simp [smulChain_def]

@[simp, grind =] theorem smulChain_neg (g : G) (a : X.RatOneChain) :
    smulChain g (-a) = -smulChain g a := by simp [smulChain_def]

@[simp, grind =] theorem smulChain_smul (g : G) (q : ℚ) (a : X.RatOneChain) :
    smulChain g (q • a) = q • smulChain g a := by simp [smulChain_def]
end SmulChainAPI

/-! ### $\ell^1$ and $\ell^\infty$ Norms on Rational $1$-Chains -/

/-- The $\ell^1$ norm $\|a\|_1 = \sum_{d \in \mathrm{supp}(a)} a_d$ of a rational $1$-chain `a`. -/
noncomputable def l1Norm (a : X.RatOneChain) : ℝ := ∑ d ∈ a.orientedSupport, (a.posCoeff d : ℝ)

lemma l1Norm_def (a : X.RatOneChain) : a.l1Norm = ∑ d ∈ a.orientedSupport, (a.posCoeff d : ℝ) := rfl

/-- Half-sum formula `a.l1Norm = (1 / 2) * ∑ d ∈ a.1.support, |(a.signedCoeff d : ℝ)|`. -/
theorem l1Norm_eq_half_sum_abs (a : X.RatOneChain) :
    a.l1Norm = (1 / 2 : ℝ) * ∑ d ∈ a.val.support, |(a.signedCoeff d : ℝ)| := by
  classical
  let symmEmb : X.Dart ↪ X.Dart := ⟨Dart.symm, Dart.symm_involutive.injective⟩
  let posSet := a.orientedSupport; let negSet := posSet.map symmEmb
  have hdisj : Disjoint posSet negSet := by
    rw [Finset.disjoint_left]; intro d hd hneg
    obtain ⟨d', hd', rfl⟩ := Finset.mem_map.mp hneg; exact symm_notMem_orientedSupport hd' hd
  have hunion : a.val.support = posSet ∪ negSet := by
    ext d; rw [Finsupp.mem_support_iff, ← signedCoeff_def, Finset.mem_union]
    refine ⟨fun hne ↦ ?_, fun h ↦ ?_⟩
    · rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine Or.inr (Finset.mem_map.mpr ⟨d.symm, ?_, d.symm_symm⟩)
        rw [mem_orientedSupport_iff, signedCoeff_symm]; linarith
      · exact Or.inl (mem_orientedSupport_iff.mpr hgt)
    · rcases h with hp | hn
      · exact (mem_orientedSupport_iff.mp hp).ne'
      · obtain ⟨d', hd', rfl⟩ := Finset.mem_map.mp hn; change a.signedCoeff d'.symm ≠ 0
        rw [signedCoeff_symm, neg_ne_zero]; exact (mem_orientedSupport_iff.mp hd').ne'
  rw [hunion, Finset.sum_union hdisj, Finset.sum_map]
  have hpos_eq : ∑ d ∈ posSet, |(a.signedCoeff d : ℝ)| = a.l1Norm := by
    rw [l1Norm_def]; refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [posCoeff_eq_signedCoeff_of_mem_orientedSupport hd,
      abs_of_pos (by exact_mod_cast mem_orientedSupport_iff.mp hd)]
  have hneg_eq : ∑ d ∈ posSet, |(a.signedCoeff (symmEmb d) : ℝ)| = a.l1Norm := by
    rw [← hpos_eq]; exact Finset.sum_congr rfl fun d _ ↦ by
      change |(a.signedCoeff d.symm : ℝ)| = |(a.signedCoeff d : ℝ)|; simp
  rw [hpos_eq, hneg_eq]; ring

lemma l1Norm_eq_half_sum_abs_of_subset (a : X.RatOneChain) {S : Finset X.Dart}
    (hS : a.val.support ⊆ S) : a.l1Norm = (1 / 2 : ℝ) * ∑ d ∈ S, |(a.signedCoeff d : ℝ)| := by
  rw [l1Norm_eq_half_sum_abs]; congr 1
  exact Finset.sum_subset hS fun d _ hd ↦ by
    have : a.signedCoeff d = 0 := Finsupp.notMem_support_iff.mp hd; simp [this]

@[simp, grind =] theorem l1Norm_zero : (0 : X.RatOneChain).l1Norm = 0 := by simp [l1Norm_def]

/-- Nonnegativity of `SimpleGraph.RatOneChain.l1Norm`. -/
theorem l1Norm_nonneg (a : X.RatOneChain) : 0 ≤ a.l1Norm :=
  Finset.sum_nonneg fun d _ ↦ by exact_mod_cast a.posCoeff_nonneg d

/-- Definiteness of `SimpleGraph.RatOneChain.l1Norm`. -/
theorem l1Norm_eq_zero_iff {a : X.RatOneChain} : a.l1Norm = 0 ↔ a = 0 := by
  refine ⟨fun h ↦ ext fun d ↦ ?_, fun h ↦ by subst h; exact l1Norm_zero⟩
  rw [l1Norm_eq_half_sum_abs] at h
  have hsum : ∑ d' ∈ a.val.support, |(a.signedCoeff d' : ℝ)| = 0 := by linarith
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ abs_nonneg _)).mp hsum
  by_contra hne
  have habs := hall d (Finsupp.mem_support_iff.mpr hne)
  rw [abs_eq_zero, Rat.cast_eq_zero] at habs; exact hne habs

/-- `a.orientedSupport` is nonempty iff `0 < a.l1Norm`. -/
theorem orientedSupport_nonempty_iff_l1Norm_pos {a : X.RatOneChain} :
    a.orientedSupport.Nonempty ↔ 0 < a.l1Norm := by
  refine ⟨fun ⟨d, hd⟩ ↦ ?_, fun hpos ↦ ?_⟩
  · have hd_pos : (0 : ℝ) < (a.posCoeff d : ℝ) := by
      rw [posCoeff_eq_signedCoeff_of_mem_orientedSupport hd]
      exact_mod_cast mem_orientedSupport_iff.mp hd
    exact hd_pos.trans_le (Finset.single_le_sum (f := fun d' ↦ (a.posCoeff d' : ℝ))
      (fun d' _ ↦ by exact_mod_cast a.posCoeff_nonneg d') hd)
  · by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have : a.l1Norm = 0 := by simp [l1Norm_def, hempty]
    linarith

@[simp, grind =] theorem l1Norm_neg (a : X.RatOneChain) : (-a).l1Norm = a.l1Norm := by
  rw [l1Norm_def, orientedSupport_neg, Finset.sum_map, l1Norm_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by simp

@[simp, grind =] theorem l1Norm_smul (q : ℚ) (a : X.RatOneChain) :
    (q • a).l1Norm = |(q : ℝ)| * a.l1Norm := by
  classical
  rw [l1Norm_eq_half_sum_abs_of_subset (q • a) Finsupp.support_smul, l1Norm_eq_half_sum_abs a]
  have hsum : ∑ d ∈ a.val.support, |((q • a).signedCoeff d : ℝ)| =
      |(q : ℝ)| * ∑ d ∈ a.val.support, |(a.signedCoeff d : ℝ)| := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [abs_mul]
  rw [hsum]; ring

/-- Triangle inequality for `SimpleGraph.RatOneChain.l1Norm`. -/
theorem l1Norm_add_le (a b : X.RatOneChain) : (a + b).l1Norm ≤ a.l1Norm + b.l1Norm := by
  classical
  rw [l1Norm_eq_half_sum_abs_of_subset (a + b) Finsupp.support_add,
    l1Norm_eq_half_sum_abs_of_subset a Finset.subset_union_left,
    l1Norm_eq_half_sum_abs_of_subset b Finset.subset_union_right,
    ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ ↦ ?_) (by norm_num)
  simpa only [signedCoeff_add, Rat.cast_add] using
    abs_add_le (a.signedCoeff d : ℝ) (b.signedCoeff d : ℝ)

/-- Subadditive difference bound for `SimpleGraph.RatOneChain.l1Norm`. -/
theorem l1Norm_sub_le (a b : X.RatOneChain) : (a - b).l1Norm ≤ a.l1Norm + b.l1Norm := by
  simpa only [sub_eq_add_neg, l1Norm_neg] using l1Norm_add_le a (-b)

/-- Finite-sum triangle inequality for `SimpleGraph.RatOneChain.l1Norm`. -/
theorem l1Norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → X.RatOneChain) :
    (∑ i ∈ s, f i).l1Norm ≤ ∑ i ∈ s, (f i).l1Norm := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (l1Norm_add_le _ _).trans (add_le_add_right ih _)

@[simp, grind =] theorem l1Norm_singleDart (d : X.Dart) : (singleDart d).l1Norm = 1 := by
  simp [l1Norm_def, posCoeff_def]

/-- The $\ell^1$ norm of `walkChain p` is bounded above by the walk length `p.length`. -/
theorem l1Norm_walkChain_le_length {u v : V} (p : X.Walk u v) :
    (walkChain p).l1Norm ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
    rw [walkChain_cons, Walk.length_cons, Nat.cast_add, Nat.cast_one]
    have hle := l1Norm_add_le (singleDart ⟨(u, w), h⟩) (walkChain p)
    rw [l1Norm_singleDart] at hle; linarith

@[simp, grind =] theorem l1Norm_mapIso {Y : SimpleGraph W} (f : X ≃g Y) (a : X.RatOneChain) :
    (a.mapIso f).l1Norm = a.l1Norm := by
  let e : X.Dart ≃ Y.Dart :=
    { toFun := f.toHom.mapDart, invFun := f.symm.toHom.mapDart
      left_inv := fun d ↦ by ext <;> simp, right_inv := fun d ↦ by ext <;> simp }
  have hor : (a.mapIso f).orientedSupport = a.orientedSupport.map e.toEmbedding := by
    ext d; simp only [mem_orientedSupport_iff, signedCoeff_mapIso, Finset.mem_map,
      Equiv.coe_toEmbedding]
    refine ⟨fun hd ↦ ⟨e.symm d, hd, e.apply_symm_apply d⟩, ?_⟩
    rintro ⟨d', hd', rfl⟩; change 0 < a.signedCoeff (e.symm (e d')); rwa [e.symm_apply_apply]
  rw [l1Norm_def, l1Norm_def, hor, Finset.sum_map]; refine Finset.sum_congr rfl fun d _ ↦ ?_
  change (((a.mapIso f).posCoeff (f.toHom.mapDart d) : ℚ) : ℝ) = _
  rw [posCoeff_def, signedCoeff_mapIso_mapDart, ← posCoeff_def]

@[simp, grind =] theorem l1Norm_smulChain {G : Type*} [Group G] [MulAction G V]
    [X.IsIsometricAction G] (g : G) (a : X.RatOneChain) : (smulChain g a).l1Norm = a.l1Norm :=
  l1Norm_mapIso (X.mulActionIso g) a

/-- Each individual coefficient $|a_d|$ is bounded above by `a.l1Norm`. -/
theorem abs_signedCoeff_le_l1Norm (a : X.RatOneChain) (d : X.Dart) :
    |(a.signedCoeff d : ℝ)| ≤ a.l1Norm := by
  by_cases h0 : a.signedCoeff d = 0
  · simp [h0, a.l1Norm_nonneg]
  · rcases lt_or_gt_of_ne h0 with hneg | hpos
    · have hmem : d.symm ∈ a.orientedSupport := by
        rw [mem_orientedSupport_iff, signedCoeff_symm]; linarith
      have hle : (a.posCoeff d.symm : ℝ) ≤ ∑ d' ∈ a.orientedSupport, (a.posCoeff d' : ℝ) :=
        Finset.single_le_sum (f := fun d' ↦ (a.posCoeff d' : ℝ))
          (fun d' _ ↦ by exact_mod_cast a.posCoeff_nonneg d') hmem
      rw [← l1Norm_def, posCoeff_eq_signedCoeff_of_mem_orientedSupport hmem, signedCoeff_symm,
        Rat.cast_neg] at hle; rwa [abs_of_neg (by exact_mod_cast hneg)]
    · have hmem : d ∈ a.orientedSupport := mem_orientedSupport_iff.mpr hpos
      have hle : (a.posCoeff d : ℝ) ≤ ∑ d' ∈ a.orientedSupport, (a.posCoeff d' : ℝ) :=
        Finset.single_le_sum (f := fun d' ↦ (a.posCoeff d' : ℝ))
          (fun d' _ ↦ by exact_mod_cast a.posCoeff_nonneg d') hmem
      rw [← l1Norm_def, posCoeff_eq_signedCoeff_of_mem_orientedSupport hmem] at hle
      rwa [abs_of_pos (by exact_mod_cast hpos)]

/-- Restricting to an unoriented edge set does not increase `l1Norm`. -/
theorem l1Norm_restrictUnoriented_le (a : X.RatOneChain) (E : Set (Sym2 V)) :
    (a.restrictUnoriented E).l1Norm ≤ a.l1Norm := by
  rw [l1Norm_def, l1Norm_def]
  have hsub : (a.restrictUnoriented E).orientedSupport ⊆ a.orientedSupport := fun d hd ↦
    (mem_orientedSupport_restrictUnoriented_iff.mp hd).1
  refine (Finset.sum_congr rfl fun d hd ↦ ?_).le.trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ ↦ by exact_mod_cast a.posCoeff_nonneg d)
  rw [posCoeff_restrictUnoriented_of_mem (mem_orientedSupport_restrictUnoriented_iff.mp hd).2]

/-- The $\ell^\infty$ norm $\|a\|_\infty = \max_{d \in \mathrm{supp}(a)} |a_d|$ of a rational
$1$-chain `a`. -/
noncomputable def linfNorm (a : X.RatOneChain) : ℝ :=
  ((a.orientedSupport.sup fun d ↦ Real.toNNReal (a.posCoeff d : ℝ) : NNReal) : ℝ)

lemma linfNorm_def (a : X.RatOneChain) :
    a.linfNorm =
      ((a.orientedSupport.sup fun d ↦ Real.toNNReal (a.posCoeff d : ℝ) : NNReal) : ℝ) := rfl

@[simp, grind =] theorem linfNorm_zero : (0 : X.RatOneChain).linfNorm = 0 := by simp [linfNorm_def]

/-- Nonnegativity of `SimpleGraph.RatOneChain.linfNorm`. -/
theorem linfNorm_nonneg (a : X.RatOneChain) : 0 ≤ a.linfNorm := NNReal.coe_nonneg _

/-- Upper-bound characterization of `linfNorm` for `0 ≤ B`. -/
theorem linfNorm_le_iff {a : X.RatOneChain} {B : ℝ} (hB : 0 ≤ B) :
    a.linfNorm ≤ B ↔ ∀ d : X.Dart, (a.posCoeff d : ℝ) ≤ B := by
  rw [linfNorm_def]
  have hB' : B = ((Real.toNNReal B : NNReal) : ℝ) := (Real.coe_toNNReal B hB).symm
  nth_rw 1 [hB']; rw [NNReal.coe_le_coe, Finset.sup_le_iff]
  refine ⟨fun h d ↦ ?_, fun h d _ ↦ Real.toNNReal_le_toNNReal (h d)⟩
  by_cases hd : d ∈ a.orientedSupport
  · exact (Real.toNNReal_le_toNNReal_iff hB).mp (h d hd)
  · rw [posCoeff_eq_zero_of_notMem_orientedSupport hd, Rat.cast_zero]; exact hB

/-- Every positive dart coefficient is bounded above by `linfNorm`. -/
theorem posCoeff_le_linfNorm (a : X.RatOneChain) (d : X.Dart) :
    (a.posCoeff d : ℝ) ≤ a.linfNorm := (linfNorm_le_iff a.linfNorm_nonneg).mp le_rfl d

/-- Every signed dart coefficient $|a_d|$ is bounded above by `linfNorm`. -/
theorem abs_signedCoeff_le_linfNorm (a : X.RatOneChain) (d : X.Dart) :
    |(a.signedCoeff d : ℝ)| ≤ a.linfNorm := by
  rcases le_total 0 (a.signedCoeff d) with h | h
  · have hp : a.posCoeff d = a.signedCoeff d := max_eq_left h
    rw [abs_of_nonneg (by exact_mod_cast h), ← hp]; exact a.posCoeff_le_linfNorm d
  · have hp : a.posCoeff d.symm = -a.signedCoeff d := by
      rw [posCoeff_def, signedCoeff_symm, max_eq_left (neg_nonneg.mpr h)]
    have hle := a.posCoeff_le_linfNorm d.symm
    rw [hp, Rat.cast_neg] at hle; rwa [abs_of_nonpos (by exact_mod_cast h)]

/-- Comparison `linfNorm ≤ l1Norm` on rational $1$-chains. -/
theorem linfNorm_le_l1Norm (a : X.RatOneChain) : a.linfNorm ≤ a.l1Norm := by
  rw [linfNorm_le_iff a.l1Norm_nonneg]; intro d
  have hle : (a.posCoeff d : ℝ) ≤ |(a.signedCoeff d : ℝ)| := by
    rw [posCoeff_def, Rat.cast_max, Rat.cast_zero]; exact max_le (le_abs_self _) (abs_nonneg _)
  exact hle.trans (a.abs_signedCoeff_le_l1Norm d)

/-- Cardinality-times-$\ell^\infty$ upper bound on `l1Norm`. -/
theorem l1Norm_le_card_orientedSupport_mul_linfNorm (a : X.RatOneChain) :
    a.l1Norm ≤ (a.orientedSupport.card : ℝ) * a.linfNorm := by
  rw [l1Norm_def]
  calc ∑ d ∈ a.orientedSupport, (a.posCoeff d : ℝ)
    _ ≤ ∑ _d ∈ a.orientedSupport, a.linfNorm :=
      Finset.sum_le_sum fun d _ ↦ a.posCoeff_le_linfNorm d
    _ = (a.orientedSupport.card : ℝ) * a.linfNorm := by simp

/-- If `0 < a.l1Norm`, some dart in `a.orientedSupport` realizes `a.l1Norm ≤ card * posCoeff`. -/
theorem exists_mem_orientedSupport_l1Norm_le_card_mul_posCoeff {a : X.RatOneChain}
    (ha : 0 < a.l1Norm) :
    ∃ d ∈ a.orientedSupport, a.l1Norm ≤ (a.orientedSupport.card : ℝ) * (a.posCoeff d : ℝ) := by
  obtain ⟨d, hd, hmax⟩ := a.orientedSupport.exists_max_image (fun d' ↦ a.posCoeff d')
    (orientedSupport_nonempty_iff_l1Norm_pos.mpr ha)
  refine ⟨d, hd, ?_⟩; rw [l1Norm_def]
  calc ∑ d' ∈ a.orientedSupport, (a.posCoeff d' : ℝ)
    _ ≤ ∑ _d' ∈ a.orientedSupport, (a.posCoeff d : ℝ) :=
      Finset.sum_le_sum fun d' hd' ↦ by exact_mod_cast hmax d' hd'
    _ = (a.orientedSupport.card : ℝ) * (a.posCoeff d : ℝ) := by simp

/-! ### Rational Boundary Operator $\partial : C_1(X; \mathbb{Q}) \to C_0(X; \mathbb{Q})$ -/

/-- Rational boundary linear map $\partial : C_1(X; \mathbb{Q}) \to C_0(X; \mathbb{Q})$ satisfying
$\partial(d) = d_+ - d_-$ (`Finsupp.single d.snd 1 - Finsupp.single d.fst 1`) for every oriented
dart $d = (d_-, d_+)$. -/
noncomputable def boundary : X.RatOneChain →ₗ[ℚ] (V →₀ ℚ) where
  toFun a := a.val.sum fun d q ↦ (q / 2) • (Finsupp.single d.snd 1 - Finsupp.single d.fst 1)
  map_add' a b := by
    change (a.val + b.val).sum _ = a.val.sum _ + b.val.sum _
    exact Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by rw [add_div, add_smul]
  map_smul' r a := by
    dsimp only [RingHom.id_apply]; change (r • a.val).sum _ = r • a.val.sum _
    rw [Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_
    ext v
    simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

lemma boundary_def (a : X.RatOneChain) :
    boundary a =
      a.val.sum fun d q ↦ (q / 2) • (Finsupp.single d.snd 1 - Finsupp.single d.fst 1) := rfl

/-- On an elementary dart chain `singleDart d`, `boundary` evaluates to `d_+ - d_-`. -/
@[simp, grind =] theorem boundary_singleDart (d : X.Dart) :
    boundary (singleDart d) = Finsupp.single d.snd 1 - Finsupp.single d.fst 1 := by
  classical
  let f : X.Dart → ℚ → (V →₀ ℚ) :=
    fun d' q ↦ (q / 2) • (Finsupp.single d'.snd 1 - Finsupp.single d'.fst 1)
  have hsub : (singleDart d).val.support ⊆ {d, d.symm} := fun d' hd' ↦ by
    rw [singleDart_def] at hd'
    rcases Finset.mem_union.mp (Finsupp.support_sub hd') with h1 | h2
    · simp [Finset.mem_singleton.mp (Finsupp.support_single_subset h1)]
    · simp [Finset.mem_singleton.mp (Finsupp.support_single_subset h2)]
  rw [boundary_def, Finsupp.sum_of_support_subset (singleDart d).val hsub f (fun _ _ ↦ by simp [f]),
    Finset.sum_pair d.symm_ne.symm]
  change f d ((singleDart d).signedCoeff d) + f d.symm ((singleDart d).signedCoeff d.symm) = _
  rw [signedCoeff_singleDart_self, signedCoeff_singleDart_symm]; ext v
  change ((1 : ℚ) / 2) * (Finsupp.single d.snd 1 v - Finsupp.single d.fst 1 v) +
      ((-1 : ℚ) / 2) * (Finsupp.single d.fst 1 v - Finsupp.single d.snd 1 v) =
    Finsupp.single d.snd 1 v - Finsupp.single d.fst 1 v
  ring

/-- Expansion of `boundary a` over `a.orientedSupport`. -/
theorem boundary_eq_sum_orientedSupport (a : X.RatOneChain) :
    boundary a = ∑ d ∈ a.orientedSupport,
      a.posCoeff d • (Finsupp.single d.snd 1 - Finsupp.single d.fst 1) := by
  nth_rw 1 [eq_sum_orientedSupport_singleDart a]; rw [map_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by rw [LinearMap.map_smul, boundary_singleDart]

/-- Telescoping boundary formula `boundary (walkChain p) = v - u` for any walk `p : X.Walk u v`. -/
@[simp, grind =] theorem boundary_walkChain {u v : V} (p : X.Walk u v) :
    boundary (walkChain p) = Finsupp.single v 1 - Finsupp.single u 1 := by
  induction p with
  | nil => simp
  | @cons u w v h p ih =>
    rw [walkChain_cons, map_add, boundary_singleDart, ih]; dsimp only; abel

/-- Every vertex in the support of `boundary a` is an endpoint of some edge in
`a.unorientedSupport`. -/
theorem mem_support_boundary_imp_exists_unorientedSupport {a : X.RatOneChain} {v : V}
    (hv : v ∈ (boundary a).support) : ∃ e ∈ a.unorientedSupport, v ∈ e := by
  classical
  rw [boundary_eq_sum_orientedSupport, Finsupp.mem_support_iff] at hv
  let evalAt : (V →₀ ℚ) →ₗ[ℚ] ℚ := FunLike.evalLinearMap ℚ (V →₀ ℚ) v
  have hsum : ∑ d ∈ a.orientedSupport,
      evalAt (a.posCoeff d • (Finsupp.single d.snd (1 : ℚ) - Finsupp.single d.fst 1)) ≠ 0 := by
    rwa [← map_sum]
  obtain ⟨d, hd, hdv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  refine ⟨d.edge, mem_unorientedSupport_iff.mpr ⟨d, rfl, (mem_orientedSupport_iff.mp hd).ne'⟩, ?_⟩
  rw [FunLike.evalLinearMap_apply] at hdv
  simp only [FunLike.coe_smul, FunLike.coe_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hdv
  by_contra hnot
  have h1 : v ≠ d.fst := fun h ↦ hnot (by rw [h]; exact Sym2.mem_mk_left d.fst d.snd)
  have h2 : v ≠ d.snd := fun h ↦ hnot (by rw [h]; exact Sym2.mem_mk_right d.fst d.snd)
  rw [Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne h1, sub_zero, mul_zero] at hdv
  exact hdv rfl

/-- Every boundary $0$-chain has augmentation $0$: `zeroChainAugmentation (boundary a) = 0`. -/
@[simp, grind =] theorem zeroChainAugmentation_boundary_eq_zero (a : X.RatOneChain) :
    zeroChainAugmentation (boundary a) = 0 := by
  rw [boundary_eq_sum_orientedSupport, map_sum]; refine Finset.sum_eq_zero fun d _ ↦ ?_
  rw [LinearMap.map_smul, map_sub, zeroChainAugmentation_single, zeroChainAugmentation_single,
    sub_self, smul_zero]

/-- Sharp $\ell^1$ continuity of the rational boundary operator:
$\|\partial a\|_1 \le 2 \|a\|_1$ for every $a \in C_1(X; \mathbb{Q})$. -/
theorem zeroChainL1Norm_boundary_le_two_mul_l1Norm (a : X.RatOneChain) :
    zeroChainL1Norm (boundary a) ≤ 2 * a.l1Norm := by
  classical
  rw [boundary_eq_sum_orientedSupport, l1Norm_def, Finset.mul_sum]
  induction a.orientedSupport using Finset.induction_on with
  | empty => simp
  | insert d s hd ih =>
    rw [Finset.sum_insert hd, Finset.sum_insert hd]
    refine (zeroChainL1Norm_add_le _ _).trans (add_le_add ?_ ih)
    have hsmul : a.posCoeff d • (Finsupp.single d.snd (1 : ℚ) - Finsupp.single d.fst 1) =
        Finsupp.single d.snd (a.posCoeff d) - Finsupp.single d.fst (a.posCoeff d) := by
      simp [smul_sub]
    rw [hsmul, zeroChainL1Norm_sub_of_disjoint (by
        refine Disjoint.mono Finsupp.support_single_subset Finsupp.support_single_subset ?_
        rw [Finset.disjoint_singleton]; exact d.snd_ne_fst),
      zeroChainL1Norm_single, zeroChainL1Norm_single,
      abs_of_nonneg (by exact_mod_cast a.posCoeff_nonneg d)]; linarith

end RatOneChain

/-- Non-vacuity witness on `completeGraph (Fin 2)`: the single-dart chain from `0` to `1` is
nonzero, has $\ell^1$ and $\ell^\infty$ norms equal to `1`, and achieves equality in
`zeroChainL1Norm (boundary a) = 2 * a.l1Norm`. -/
theorem exists_ratOneChain_completeGraph_fin2_norm_and_boundary_sharp :
    ∃ a : (completeGraph (Fin 2)).RatOneChain,
      a ≠ 0 ∧ a.l1Norm = 1 ∧ a.linfNorm = 1 ∧
        zeroChainL1Norm (RatOneChain.boundary a) = 2 := by
  let d : (completeGraph (Fin 2)).Dart := ⟨(0, 1), by decide⟩
  refine ⟨RatOneChain.singleDart d, ?_, RatOneChain.l1Norm_singleDart d, ?_, ?_⟩
  · intro h0; have := congrArg (fun x ↦ x.signedCoeff d) h0; simp at this
  · apply le_antisymm
    · simpa [RatOneChain.l1Norm_singleDart d] using (RatOneChain.singleDart d).linfNorm_le_l1Norm
    · simpa [RatOneChain.posCoeff_def] using (RatOneChain.singleDart d).posCoeff_le_linfNorm d
  · rw [RatOneChain.boundary_singleDart, zeroChainL1Norm_sub_of_disjoint (by
        refine Disjoint.mono Finsupp.support_single_subset Finsupp.support_single_subset ?_
        rw [Finset.disjoint_singleton]; decide), zeroChainL1Norm_single, zeroChainL1Norm_single]
    norm_num

end RatOneChain

end SimpleGraph
