module

public import PaperLib.RepresentationTheory.Symmetric.Branching
public import PaperLib.RepresentationTheory.SymmetricGroup.Kronecker
public import TauCeti.Combinatorics.Young.Kostka
public import TauCeti.RepresentationTheory.Symmetric.PermutationModule.Basic
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
public import TauCeti.RepresentationTheory.Symmetric.Specht.Module

import PaperLib.Combinatorics.Young.DominanceKostka
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Tower
import TauCeti.RepresentationTheory.BaseChange
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Symmetric.PermutationModule.YoungRule
import TauCeti.RepresentationTheory.Symmetric.Specht.SubmoduleTheorem

/-!
# Distinct-Part Kronecker Positivity and Permutation Quotients of Specht Tensor Squares

For any partition $\mu \vdash n$ with distinct parts (`μ.parts.Nodup`), the rational Young
permutation module $M^\mu$ is an $\mathfrak{S}_n$-equivariant quotient (and hence, by Maschke
splitting, a direct summand) of the tensor square $S^\mu \otimes_{\mathbb{Q}} S^\mu$ of the
Specht module $S^\mu$. Consequently, by Young's rule and dominance positivity of Kostka numbers,
for every partition $\nu \vdash n$ we have $K_{\nu\mu} \le g_{\mu,\mu,\nu}$; in particular,
whenever $\nu \unrhd \mu$ in the dominance order, the Kronecker coefficient $g_{\mu,\mu,\nu}$ is
strictly positive and $S^\nu$ embeds equivariantly into $S^\mu \otimes S^\mu$ over $\mathbb{Q}$,
$\mathbb{C}$, and every field of characteristic zero.

The proof uses the $\mathfrak{S}_n$-equivariant diagonal contraction
$\Psi_\mu \colon S^\mu \otimes_{\mathbb{Q}} S^\mu \to M^\mu$ induced by
$\{t_1\} \otimes \{t_2\} \mapsto \delta_{\{t_1\}, \{t_2\}} \{t_1\}$ on tabloids, which maps
$e_t \otimes e_t$ to the column-orbit sum $\sum_{q \in C(t)} \{q \cdot t\}$. Surjectivity of
$\Psi_\mu$ is reduced by linear duality to injectivity of the column-transversality operator, which
is established by strong induction on $n$ via $\mathfrak{gl}$-type weight-raising operators
$E_{a, b}$ satisfying the energy identity
$\|E_{a, b} u\|^2 = \|E_{b, a} u\|^2 + (w_b - w_a)\|u\|^2$.

## Main declarations

* `RepresentationTheory.SymmetricGroup.tabloidDiagMap`,
  `RepresentationTheory.SymmetricGroup.tabloidDiagMap_def`,
  `RepresentationTheory.SymmetricGroup.tabloidDiagMap_single_tmul_single`:
  $\mathfrak{S}_n$-equivariant diagonal contraction $M^\mu \otimes_R M^\mu \to M^\mu$ on tabloids.
* `RepresentationTheory.SymmetricGroup.spechtSubrepresentationDiagMap`,
  `RepresentationTheory.SymmetricGroup.spechtSubrepresentationDiagMap_apply_tmul`,
  `RepresentationTheory.SymmetricGroup.spechtSubrepresentationDiagMap_polytabloid`,
  `RepresentationTheory.SymmetricGroup.spechtSubrepresentationDiagMap_surjective_of_nodup`:
  diagram-indexed diagonal contraction $S^D \otimes_R S^D \to M^{\mathrm{shape}(D)}$, evaluation
  on $e_t \otimes e_t$, and rational surjectivity when the parts of $D$ are distinct.
* `RepresentationTheory.SymmetricGroup.spechtTensorDiagMap`,
  `RepresentationTheory.SymmetricGroup.spechtTensorDiagMap_surjective_of_nodup`,
  `RepresentationTheory.SymmetricGroup.exists_section_spechtTensorDiagMap_of_nodup`:
  partition-indexed diagonal contraction $S^\mu \otimes_R S^\mu \to M^\mu$, rational surjectivity,
  and Maschke right-inverse embedding $M^\mu \hookrightarrow S^\mu \otimes_{\mathbb{Q}} S^\mu$ for
  distinct-part $\mu$.
* `RepresentationTheory.SymmetricGroup.kostkaNumber_le_spechtKroneckerCoeff_self`,
  `RepresentationTheory.SymmetricGroup.spechtKroneckerCoeff_self_pos_of_nodup`,
  `RepresentationTheory.SymmetricGroup.spechtKroneckerCoeff_conjugate_self_pos_of_nodup`:
  the Kostka lower bound $K_{\nu\mu} \le g_{\mu,\mu,\nu}$ and positivity $g_{\mu,\mu,\nu} > 0$
  (and $g_{\mu',\mu',\nu} > 0$) whenever $\mu$ has distinct parts and $\nu \unrhd \mu$.
* `RepresentationTheory.SymmetricGroup.finrank_intertwiningMap_spechtModuleBaseChange_tprod`,
  `RepresentationTheory.SymmetricGroup.exists_injective_spechtModule_tprod_self_of_nodup`,
  `RepresentationTheory.SymmetricGroup.exists_injective_spechtModuleBaseChange_tprod_self_of_nodup`,
  `RepresentationTheory.SymmetricGroup.exists_injective_spechtModuleℂ_tprod_self_of_nodup`:
  base-change invariance of Kronecker multiplicities and equivariant embeddings
  $S^\nu \hookrightarrow S^\mu \otimes S^\mu$ over $\mathbb{Q}$, any characteristic-zero field $K$,
  and $\mathbb{C}$.
* `RepresentationTheory.SymmetricGroup.distinctPartKronecker_witness_three`,
  `RepresentationTheory.SymmetricGroup.distinctPartKronecker_sharpness_two`:
  concrete non-vacuity witness at $n = 3$ ($\mu = (2, 1)$) and sharpness counterexample at $n = 2$
  ($\mu = (1, 1)$).

## References

* C. Ikenmeyer, *The Saxl conjecture and the dominance order*, Discrete Math. 338 (2015),
  1970–1975.
* G. D. James, *The Representation Theory of the Symmetric Groups*, Lecture Notes in Mathematics
  682, Springer, 1978.
* Nate Harman, Christopher Ryba, *A Tensor-Cube Version of the Saxl Conjecture*,
  arXiv:2206.13769 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators TensorProduct

namespace RepresentationTheory.SymmetricGroup

/-! ### Weight-raising operators and column-transversality nondegeneracy -/

section WeightOperators

private def fiberCard {α β : Type*} [Fintype α] [DecidableEq β] (g : α → β) (b : β) : ℕ :=
  (Finset.univ.filter fun x ↦ g x = b).card

private def dotFun {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (u v : (α → β) → ℚ) : ℚ :=
  ∑ g : α → β, u g * v g

private def normSqFun {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (u : (α → β) → ℚ) : ℚ :=
  dotFun u u

private lemma normSqFun_nonneg {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (u : (α → β) → ℚ) : 0 ≤ normSqFun u :=
  Finset.sum_nonneg fun g _ ↦ mul_self_nonneg (u g)

private lemma eq_zero_of_normSqFun_eq_zero {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    {u : (α → β) → ℚ} (h : normSqFun u = 0) : u = 0 := by
  funext g
  exact mul_self_eq_zero.mp <|
    (Finset.sum_eq_zero_iff_of_nonneg fun f _ ↦ mul_self_nonneg (u f)).mp h g (Finset.mem_univ g)

private def raiseOp {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (a b : β) (u : (α → β) → ℚ) (g : α → β) : ℚ :=
  ∑ x : α, if g x = a then u (Function.update g x b) else 0

private lemma dotFun_raiseOp {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (a b : β) (u v : (α → β) → ℚ) :
    dotFun (raiseOp a b u) v = dotFun u (raiseOp b a v) := by
  simp only [dotFun, raiseOp, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have h1 : ∀ g : α → β, (if g x = a then u (Function.update g x b) else 0) * v g =
      if g x = a then u (Function.update g x b) * v g else 0 := fun g ↦ by split_ifs <;> ring
  have h2 : ∀ h : α → β, u h * (if h x = b then v (Function.update h x a) else 0) =
      if h x = b then u h * v (Function.update h x a) else 0 := fun h ↦ by split_ifs <;> ring
  simp_rw [h1, h2, ← Finset.sum_filter]
  refine Finset.sum_nbij (fun g ↦ Function.update g x b) ?_ ?_ ?_ ?_
  · intro g _; simp
  · intro g₁ hg₁ g₂ hg₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg₁ hg₂
    funext y
    by_cases hy : y = x
    · subst hy; exact hg₁.trans hg₂.symm
    · have h := congrFun heq y
      simpa [Function.update_of_ne hy] using h
  · intro h hh
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hh
    exact ⟨Function.update h x a, by simp, by
      dsimp only
      rw [Function.update_idem, ← hh, Function.update_eq_self]⟩
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    rw [Function.update_idem, ← hg, Function.update_eq_self]

private lemma raiseOp_comm_apply {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (a b : β) (u : (α → β) → ℚ) (g : α → β) :
    raiseOp b a (raiseOp a b u) g - raiseOp a b (raiseOp b a u) g =
      ((fiberCard g b : ℚ) - (fiberCard g a : ℚ)) * u g := by
  have expand : ∀ p q : β, raiseOp p q (raiseOp q p u) g = (fiberCard g p : ℚ) * u g +
      ∑ x : α, ∑ y : α, if x ≠ y ∧ g x = p ∧ g y = q then
        u (Function.update (Function.update g x q) y p) else 0 := fun p q ↦ by
    have hsplit : ∀ x : α,
        (if g x = p then ∑ y : α, if Function.update g x q y = q then
            u (Function.update (Function.update g x q) y p) else 0 else 0) =
        (if g x = p then u g else 0) +
          ∑ y : α, if x ≠ y ∧ g x = p ∧ g y = q then
            u (Function.update (Function.update g x q) y p) else 0 := fun x ↦ by
      by_cases hgx : g x = p
      · rw [ite_eq_left hgx, ite_eq_left hgx, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
        congr 1
        · rw [ite_eq_left (Function.update_self x q g), Function.update_idem,
            Function.update_eq_self_iff.mpr hgx.symm]
        · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
          simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun y hy ↦ ?_
          have hne : y ≠ x := Finset.ne_of_mem_erase hy
          rw [Function.update_of_ne hne]; simp [hne.symm, hgx]
      · rw [ite_eq_right hgx, ite_eq_right hgx, zero_add]
        exact (Finset.sum_eq_zero fun y _ ↦ by simp [hgx]).symm
    simp only [raiseOp]; simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1; rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, fiberCard]
  rw [expand b a, expand a b]
  have hoff :
      (∑ x : α, ∑ y : α, if x ≠ y ∧ g x = b ∧ g y = a then
          u (Function.update (Function.update g x a) y b) else 0) =
      ∑ y : α, ∑ x : α, if y ≠ x ∧ g y = a ∧ g x = b then
          u (Function.update (Function.update g y b) x a) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : x ≠ y ∧ g x = b ∧ g y = a
    · rw [ite_eq_left h, ite_eq_left ⟨h.1.symm, h.2.2, h.2.1⟩, Function.update_comm h.1]
    · rw [ite_eq_right h, ite_eq_right fun hc ↦ h ⟨hc.1.symm, hc.2.2, hc.2.1⟩]
  rw [hoff]; ring

private lemma normSqFun_le_raiseOp {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (a b : β) {m_a m_b : ℕ} (hlt : m_a < m_b) {u : (α → β) → ℚ}
    (hw : ∀ g, u g ≠ 0 → fiberCard g a = m_a ∧ fiberCard g b = m_b) :
    normSqFun u ≤ normSqFun (raiseOp a b u) := by
  have heq : normSqFun (raiseOp a b u) - normSqFun (raiseOp b a u) =
      ((m_b : ℚ) - (m_a : ℚ)) * normSqFun u := by
    rw [normSqFun, dotFun_raiseOp a b u, normSqFun, dotFun_raiseOp b a u]
    simp only [dotFun, normSqFun, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    rw [← mul_sub, raiseOp_comm_apply a b u g]
    by_cases hu : u g = 0
    · simp [hu]
    · obtain ⟨ha, hb⟩ := hw g hu; rw [ha, hb]; ring
  have hdiff : (1 : ℚ) ≤ (m_b : ℚ) - (m_a : ℚ) := by
    have : (m_a : ℚ) + 1 ≤ (m_b : ℚ) := by exact_mod_cast hlt
    linarith
  have h0 := normSqFun_nonneg (raiseOp b a u)
  have hu := normSqFun_nonneg u
  nlinarith

private lemma fiberCard_update_of_eq {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    {g : α → β} {x : α} {a b : β} (hgx : g x = a) (hab : a ≠ b) (c : β) :
    fiberCard (Function.update g x b) c =
      if c = a then fiberCard g a - 1
      else if c = b then fiberCard g b + 1
      else fiberCard g c := by
  simp only [fiberCard]
  split_ifs with hca hcb
  · subst c
    have hset : (Finset.univ.filter fun y ↦ Function.update g x b y = a) =
        (Finset.univ.filter fun y ↦ g y = a).erase x := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      by_cases hyx : y = x
      · subst hyx; simp [hab.symm]
      · simp [hyx]
    rw [hset, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hgx⟩)]
  · subst c
    have hset : (Finset.univ.filter fun y ↦ Function.update g x b y = b) =
        insert x (Finset.univ.filter fun y ↦ g y = b) := by
      ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx]
    rw [hset, Finset.card_insert_of_notMem]; simp [hgx, hab]
  · congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hyx : y = x
    · subst hyx; simp [hgx, Ne.symm hca, Ne.symm hcb]
    · simp [hyx]

private lemma weight_raiseOp {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    {a b : β} (hab : a ≠ b) {w : β → ℕ} {u : (α → β) → ℚ}
    (hw : ∀ g, u g ≠ 0 → ∀ c, fiberCard g c = w c) :
    ∀ g, raiseOp a b u g ≠ 0 →
      ∀ c, fiberCard g c =
        if c = a then w a + 1 else if c = b then w b - 1 else w c := by
  intro g hne c
  have hex : ∃ x : α, g x = a ∧ u (Function.update g x b) ≠ 0 := by
    by_contra h; push Not at h
    exact hne <| Finset.sum_eq_zero fun x _ ↦ by
      split_ifs with hgx
      · exact h x hgx
      · rfl
  obtain ⟨x, hgx, huh⟩ := hex
  have hwc := hw (Function.update g x b) huh c
  rw [fiberCard_update_of_eq hgx hab c] at hwc
  split_ifs at hwc ⊢ with hca hcb
  · subst c
    have hpos : 0 < fiberCard g a :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hgx⟩⟩
    omega
  · subst c; omega
  · exact hwc

private def peelList {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} :
    List (Fin k) → ((α → Option (Fin k)) → ℚ) → (α → Option (Fin k)) → ℚ
  | [], u => u
  | i :: L, u => raiseOp none (some i) (peelList L u)

private lemma weight_peelList {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} (r : Fin k → ℕ) :
    ∀ (L : List (Fin k)), L.Nodup →
      ∀ (u : (α → Option (Fin k)) → ℚ),
        (∀ g, u g ≠ 0 → ∀ c, fiberCard g c = Option.elim c 0 r) →
        ∀ g, peelList L u g ≠ 0 →
          ∀ c, fiberCard g c =
            Option.elim c L.length fun j ↦ if j ∈ L then r j - 1 else r j
  | [], _, u, hu, g, hg, c => by simpa [peelList] using hu g hg c
  | i :: L, hnodup, u, hu, g, hg, c => by
      rw [List.nodup_cons] at hnodup
      have hstep := weight_raiseOp (by simp : (none : Option (Fin k)) ≠ some i)
        (weight_peelList r L hnodup.2 u hu) g hg c
      rw [hstep]
      cases c with
      | none => simp
      | some j =>
        by_cases hji : j = i
        · subst hji; simp [hnodup.1]
        · simp [hji]

private lemma length_lt_of_pairwise_gt {k : ℕ} (r : Fin k → ℕ) :
    ∀ (L : List (Fin k)), L.Pairwise (fun a b ↦ r b < r a) →
      (∀ j ∈ L, 0 < r j) → ∀ i, 0 < r i → (∀ j ∈ L, r j < r i) → L.length < r i
  | [], _, _, _, hi, _ => hi
  | a :: L, hpw, hpos, i, _, hlt => by
      rw [List.pairwise_cons] at hpw
      have ha : r a < r i := hlt a (List.mem_cons_self ..)
      have hL := length_lt_of_pairwise_gt r L hpw.2
        (fun j hj ↦ hpos j (List.mem_cons_of_mem a hj)) a (hpos a (List.mem_cons_self ..)) hpw.1
      simp only [List.length_cons]; omega

private lemma normSqFun_le_peelList {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (r : Fin k → ℕ) :
    ∀ (L : List (Fin k)), L.Nodup → L.Pairwise (fun a b ↦ r b < r a) →
      (∀ j ∈ L, 0 < r j) →
      ∀ (u : (α → Option (Fin k)) → ℚ),
        (∀ g, u g ≠ 0 → ∀ c, fiberCard g c = Option.elim c 0 r) →
        normSqFun u ≤ normSqFun (peelList L u)
  | [], _, _, _, _, _ => le_rfl
  | i :: L, hnodup, hpw, hpos, u, hu => by
      rw [List.nodup_cons] at hnodup; rw [List.pairwise_cons] at hpw
      have hih := normSqFun_le_peelList r L hnodup.2 hpw.2
        (fun j hj ↦ hpos j (List.mem_cons_of_mem i hj)) u hu
      have hwt := weight_peelList r L hnodup.2 u hu
      have hlt := length_lt_of_pairwise_gt r L hpw.2
        (fun j hj ↦ hpos j (List.mem_cons_of_mem i hj)) i (hpos i (List.mem_cons_self ..)) hpw.1
      refine hih.trans (normSqFun_le_raiseOp none (some i) hlt fun g hg ↦ ?_)
      exact ⟨by simpa using hwt g hg none, by simpa [hnodup.1] using hwt g hg (some i)⟩

private def assignList {α : Type*} [DecidableEq α] {k : ℕ} :
    (L : List (Fin k)) → (Fin L.length → α) → (α → Option (Fin k)) → (α → Option (Fin k))
  | [], _, g => g
  | i :: L, p, g => assignList L (p ∘ Fin.succ) (Function.update g (p 0) (some i))

private lemma assignList_apply_of_forall_ne {α : Type*} [DecidableEq α] {k : ℕ} :
    ∀ (L : List (Fin k)) (p : Fin L.length → α) (g : α → Option (Fin k)) (x : α),
      (∀ t, p t ≠ x) → assignList L p g x = g x
  | [], _, _, _, _ => rfl
  | _ :: L, p, g, x, hne => by
      rw [assignList, assignList_apply_of_forall_ne L (p ∘ Fin.succ) _ x (fun s ↦ hne s.succ),
        Function.update_of_ne (hne 0).symm]

private lemma assignList_apply_of_mem {α : Type*} [DecidableEq α] {k : ℕ} :
    ∀ (L : List (Fin k)) (p : Fin L.length → α) (_ : Function.Injective p)
      (g : α → Option (Fin k)) (t : Fin L.length),
      assignList L p g (p t) = some (L.get t)
  | [], _, _, _, t => Fin.elim0 t
  | _ :: L, p, hp, g, t => by
      refine Fin.cases ?_ ?_ t
      · rw [assignList, assignList_apply_of_forall_ne L (p ∘ Fin.succ) _ (p 0)
            (fun s hs ↦ Fin.succ_ne_zero s (hp hs)), Function.update_self]; rfl
      · intro s
        exact assignList_apply_of_mem L (p ∘ Fin.succ) (hp.comp (Fin.succ_injective _)) _ s

private lemma peelList_eq_sum_assignList {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} :
    ∀ (L : List (Fin k)) (u : (α → Option (Fin k)) → ℚ) (g : α → Option (Fin k)),
      peelList L u g =
        ∑ p ∈ Finset.univ.filter (fun p : Fin L.length → α ↦
            Function.Injective p ∧ ∀ t, g (p t) = none),
          u (assignList L p g)
  | [], u, g => by
      have huniq : Finset.univ.filter (fun p : Fin ([] : List (Fin k)).length → α ↦
          Function.Injective p ∧ ∀ t, g (p t) = none) = {Fin.elim0} := by
        ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun _ ↦ funext fun x ↦ Fin.elim0 x,
          fun hp ↦ hp ▸ ⟨fun a ↦ Fin.elim0 a, fun t ↦ Fin.elim0 t⟩⟩
      rw [huniq, Finset.sum_singleton]; rfl
  | i :: L, u, g => by
      simp only [peelList, raiseOp]; rw [← Finset.sum_filter]
      simp_rw [peelList_eq_sum_assignList L u]; rw [Finset.sum_sigma']
      refine Finset.sum_nbij (fun s : Σ _ : α, Fin L.length → α ↦ Fin.cons s.1 s.2) ?_ ?_ ?_ ?_
      · intro ⟨x, q⟩ hs
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
        have hqne : ∀ t, q t ≠ x := fun t htx ↦ by
          have h := hs.2.2 t; rw [htx, Function.update_self] at h; exact Option.some_ne_none i h
        have hqg : ∀ t, g (q t) = none := fun t ↦ by
          have h := hs.2.2 t; rwa [Function.update_of_ne (hqne t)] at h
        refine ⟨fun a b hab ↦ ?_, fun t ↦ Fin.cases hs.1 hqg t⟩
        revert hab
        refine Fin.cases ?_ ?_ a <;> refine Fin.cases ?_ ?_ b
        · intro _; rfl
        · intro s hab; exact absurd hab.symm (hqne s)
        · intro s hab; exact absurd hab (hqne s)
        · intro s₁ s₂ hab; exact congrArg Fin.succ (hs.2.1 hab)
      · intro ⟨x₁, q₁⟩ _ ⟨x₂, q₂⟩ _ heq
        have hx : x₁ = x₂ := by simpa using congrFun heq 0
        subst hx
        have hq : q₁ = q₂ := funext fun s ↦ by simpa using congrFun heq s.succ
        subst hq; rfl
      · intro p hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨⟨p 0, p ∘ Fin.succ⟩, ?_, funext fun t ↦ Fin.cases rfl (fun _ ↦ rfl) t⟩
        simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hp.2 0, hp.1.comp (Fin.succ_injective _), fun t ↦ ?_⟩
        dsimp only [Function.comp_apply]
        rw [Function.update_of_ne (fun h ↦ Fin.succ_ne_zero t (hp.1 h))]
        exact hp.2 t.succ
      · intro ⟨x, q⟩ _
        simp only [assignList, Fin.cons_zero]
        have hcomp : Fin.cons x q ∘ Fin.succ = q := funext fun _ ↦ rfl
        rw [hcomp]

private abbrev IsColAssign {α : Type*} [Fintype α] {k : ℕ} (r : Fin k → ℕ) (c : α → ℕ) : Prop :=
  ∀ j : ℕ, (Finset.univ.filter fun x : α ↦ c x = j).card =
    (Finset.univ.filter fun i : Fin k ↦ j < r i).card

private abbrev IsTransverse {α : Type*} {k : ℕ} (r : Fin k → ℕ) (c : α → ℕ)
    (f : α → Fin k) : Prop :=
  (∀ x, c x < r (f x)) ∧ (∀ x y, c x = c y → f x = f y → x = y)

private lemma exists_sorted_distinct_list {k : ℕ} (r : Fin k → ℕ)
    (hr : ∀ i j : Fin k, 0 < r i → r i = r j → i = j) :
    ∀ (S : Finset (Fin k)), (∀ i ∈ S, 0 < r i) →
      ∃ L : List (Fin k), L.Nodup ∧ (∀ i, i ∈ L ↔ i ∈ S) ∧ L.Pairwise (fun a b ↦ r b < r a) := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro hpos
    by_cases hne : S.Nonempty
    · obtain ⟨a, haS, hamax⟩ := Finset.exists_max_image S r hne
      obtain ⟨L', hnodup', hmem', hpw'⟩ :=
        ih (S.erase a) (Finset.erase_ssubset haS) fun i hi ↦ hpos i (Finset.mem_of_mem_erase hi)
      refine ⟨a :: L', List.nodup_cons.mpr ⟨fun haL ↦ (Finset.notMem_erase a S) ((hmem' a).mp haL),
        hnodup'⟩, fun i ↦ ?_, List.pairwise_cons.mpr ⟨fun b hb ↦ ?_, hpw'⟩⟩
      · rw [List.mem_cons, hmem', Finset.mem_erase]
        refine ⟨by rintro (rfl | ⟨_, hi⟩); exacts [haS, hi], fun hi ↦ ?_⟩
        by_cases hia : i = a
        · exact Or.inl hia
        · exact Or.inr ⟨hia, hi⟩
      · have hbS := (hmem' b).mp hb
        have hba : b ≠ a := (Finset.mem_erase.mp hbS).1
        have hle : r b ≤ r a := hamax b (Finset.mem_of_mem_erase hbS)
        have hne' : r b ≠ r a := fun h ↦ hba (hr b a (hpos b (Finset.mem_of_mem_erase hbS)) h)
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne; subst hne
      exact ⟨[], List.nodup_nil, fun _ ↦ by simp, List.Pairwise.nil⟩

private lemma peelList_vExt_embedA {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (L : List (Fin k)) (A : Finset α) (hA : A.card = L.length)
    (v : (α → Fin k) → ℚ) (f' : {x : α // x ∉ A} → Fin k) :
    peelList L (fun g ↦ if h : ∀ x, (g x).isSome then v (fun x ↦ (g x).get (h x)) else 0)
        (fun x ↦ if hx : x ∈ A then none else some (f' ⟨x, hx⟩)) =
      ∑ σ : ↥A ≃ Fin L.length,
        v (fun x ↦ if hx : x ∈ A then L.get (σ ⟨x, hx⟩) else f' ⟨x, hx⟩) := by
  classical
  rw [peelList_eq_sum_assignList]
  symm
  refine Finset.sum_nbij (fun (σ : ↥A ≃ Fin L.length) (t : Fin L.length) ↦ (σ.symm t).val)
    ?_ ?_ ?_ ?_
  · intro σ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Subtype.val_injective.comp σ.symm.injective, fun t ↦ dite_eq_left (σ.symm t).property⟩
  · intro σ₁ _ σ₂ _ h
    exact Equiv.symm_bijective.injective <| Equiv.ext fun t ↦ Subtype.ext (congrFun h t)
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hpA : ∀ t, p t ∈ A := fun t ↦ by
      by_contra ht
      have h := hp.2 t
      rw [dite_eq_right ht] at h
      exact Option.some_ne_none _ h
    let q : Fin L.length → ↥A := fun t ↦ ⟨p t, hpA t⟩
    have hqbij : Function.Bijective q := (Fintype.bijective_iff_injective_and_card q).mpr
      ⟨fun a b h ↦ hp.1 (congrArg Subtype.val h), by rw [Fintype.card_fin, Fintype.card_coe, hA]⟩
    exact ⟨(Equiv.ofBijective q hqbij).symm, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
  · intro σ _
    have hinj : Function.Injective (fun t : Fin L.length ↦ (σ.symm t).val) :=
      fun a b h ↦ σ.symm.injective (Subtype.ext h)
    have hasgn : ∀ x : α,
        assignList L (fun t ↦ (σ.symm t).val)
            (fun y ↦ if hy : y ∈ A then none else some (f' ⟨y, hy⟩)) x =
          some (if hx : x ∈ A then L.get (σ ⟨x, hx⟩) else f' ⟨x, hx⟩) := fun x ↦ by
      by_cases hx : x ∈ A
      · have hpx : (σ.symm (σ ⟨x, hx⟩)).val = x := congrArg Subtype.val (σ.symm_apply_apply _)
        conv_lhs => rw [← hpx]
        rw [assignList_apply_of_mem L (fun t ↦ (σ.symm t).val) hinj _ (σ ⟨x, hx⟩), dite_eq_left hx]
      · rw [assignList_apply_of_forall_ne L _ _ x (fun t ht ↦ hx (ht ▸ (σ.symm t).property)),
          dite_eq_right hx, dite_eq_right hx]
    have hsome : ∀ x, (assignList L (fun t ↦ (σ.symm t).val)
        (fun y ↦ if hy : y ∈ A then none else some (f' ⟨y, hy⟩)) x).isSome := fun x ↦ by
      rw [hasgn x]; rfl
    rw [dite_eq_left hsome]
    congr 1; funext x; simp [hasgn x]

private lemma sum_peel_transverse_eq {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    {r : Fin k → ℕ} {L : List (Fin k)} (hLnodup : L.Nodup)
    (hLmem : ∀ i, i ∈ L ↔ 0 < r i) {A : Finset α} (hA : A.card = L.length)
    (c' : {x : α // x ∉ A} → ℕ) (v : (α → Fin k) → ℚ) :
    let c : α → ℕ := fun x ↦ if hx : x ∈ A then 0 else c' ⟨x, hx⟩ + 1
    (∑ f' ∈ Finset.univ.filter (fun f' : {x : α // x ∉ A} → Fin k ↦
        IsTransverse (fun i ↦ r i - 1) c' f'),
      ∑ σ : ↥A ≃ Fin L.length,
        v (fun x ↦ if hx : x ∈ A then L.get (σ ⟨x, hx⟩) else f' ⟨x, hx⟩)) =
      ∑ f ∈ Finset.univ.filter (fun f : α → Fin k ↦ IsTransverse r c f), v f := by
  classical
  intro c
  rw [Finset.sum_sigma']
  refine Finset.sum_nbij
    (fun s : Σ _ : {x : α // x ∉ A} → Fin k, ↥A ≃ Fin L.length ↦
      fun x ↦ if hx : x ∈ A then L.get (s.2 ⟨x, hx⟩) else s.1 ⟨x, hx⟩) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro ⟨f', σ⟩ hs
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
      true_and, and_true] at hs ⊢
    refine ⟨fun x ↦ ?_, fun x y hxy hfxy ↦ ?_⟩
    · by_cases hx : x ∈ A
      · simp only [c, dite_eq_left hx]; exact (hLmem _).mp (List.get_mem L _)
      · simp only [c, dite_eq_right hx]
        have hlt : c' ⟨x, hx⟩ < r (f' ⟨x, hx⟩) - 1 := hs.1 ⟨x, hx⟩
        omega
    · by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
      · simp only [dite_eq_left hx, dite_eq_left hy] at hfxy
        exact congrArg Subtype.val (σ.injective ((List.nodup_iff_injective_get.mp hLnodup) hfxy))
      · simp only [c, dite_eq_left hx, dite_eq_right hy] at hxy; omega
      · simp only [c, dite_eq_right hx, dite_eq_left hy] at hxy; omega
      · simp only [dite_eq_right hx, dite_eq_right hy] at hfxy
        simp only [c, dite_eq_right hx, dite_eq_right hy] at hxy
        exact congrArg Subtype.val (hs.2 ⟨x, hx⟩ ⟨y, hy⟩ (by omega) hfxy)
  · intro ⟨f₁, σ₁⟩ _ ⟨f₂, σ₂⟩ _ heq
    have hf : f₁ = f₂ := funext fun y ↦ by simpa [y.property] using congrFun heq y.val
    have hσ : σ₁ = σ₂ := Equiv.ext fun x ↦
      (List.nodup_iff_injective_get.mp hLnodup) (by simpa [x.property] using congrFun heq x.val)
    subst hf; subst hσ; rfl
  · intro f hf
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    let f' : {x : α // x ∉ A} → Fin k := fun y ↦ f y.val
    have hmemL : ∀ x : ↥A, f x.val ∈ L := fun x ↦
      (hLmem _).mpr (by simpa [c, x.property] using hf.1 x.val)
    let toIdx : ↥A → Fin L.length := fun x ↦
      ⟨L.idxOf (f x.val), List.idxOf_lt_length_iff.mpr (hmemL x)⟩
    have htoIdx_get : ∀ x : ↥A, L.get (toIdx x) = f x.val := fun x ↦ by
      simp [toIdx, List.getElem_idxOf]
    have hbij : Function.Bijective toIdx := (Fintype.bijective_iff_injective_and_card toIdx).mpr
      ⟨fun x₁ x₂ h ↦ Subtype.ext (hf.2 x₁.val x₂.val (by simp [c, x₁.property, x₂.property])
          (by rw [← htoIdx_get x₁, ← htoIdx_get x₂, h])),
        by rw [Fintype.card_coe, Fintype.card_fin, hA]⟩
    let σ : ↥A ≃ Fin L.length := Equiv.ofBijective toIdx hbij
    refine ⟨⟨f', σ⟩, ?_, funext fun x ↦ ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ,
        true_and, and_true]
      refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun y₁ y₂ hc' hf' ↦ Subtype.ext (hf.2 y₁.val y₂.val ?_ hf')⟩
      · have h := hf.1 y; simp only [c, dite_eq_right hy] at h; dsimp only [f']; omega
      · simp only [c, dite_eq_right y₁.property, dite_eq_right y₂.property, hc']
    · by_cases hx : x ∈ A
      · simp only [dite_eq_left hx]; exact htoIdx_get ⟨x, hx⟩
      · simp only [dite_eq_right hx, f']

private lemma eq_zero_of_sum_transverse_eq_zero :
    ∀ (N : ℕ) {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ} (r : Fin k → ℕ),
      Fintype.card α = N →
      (∑ i : Fin k, r i = N) →
      (∀ i j : Fin k, 0 < r i → r i = r j → i = j) →
      ∀ (v : (α → Fin k) → ℚ),
        (∀ f, v f ≠ 0 → ∀ i, fiberCard f i = r i) →
        (∀ c : α → ℕ, IsColAssign r c →
          ∑ f ∈ Finset.univ.filter (fun f ↦ IsTransverse r c f), v f = 0) →
        v = 0 := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro α _ _ k r hcard hsum hr v hv_wt hv_sum
    rcases Nat.eq_zero_or_pos N with rfl | hNpos
    · have : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
      have hr0 : ∀ i : Fin k, r i = 0 := fun i ↦ by
        have := Finset.single_le_sum (fun j _ ↦ Nat.zero_le (r j)) (Finset.mem_univ i); omega
      have h0 := hv_sum isEmptyElim fun j ↦ by simp [hr0]
      have huniq : Finset.univ.filter (fun f : α → Fin k ↦ IsTransverse r isEmptyElim f) =
          {isEmptyElim} := by
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun _ ↦ funext isEmptyElim, fun hf ↦ hf ▸ ⟨isEmptyElim, fun x ↦ isEmptyElim x⟩⟩
      rw [huniq, Finset.sum_singleton] at h0
      funext f; rw [show f = isEmptyElim from funext isEmptyElim, h0]; rfl
    · set S : Finset (Fin k) := Finset.univ.filter fun i ↦ 0 < r i
      have hSpos : 0 < S.card := Finset.card_pos.mpr <| by
        by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
        have h0 : ∑ i : Fin k, r i = 0 := Finset.sum_eq_zero fun i _ ↦ by
          by_contra hi
          exact Finset.notMem_empty i (h ▸ Finset.mem_filter.mpr
            ⟨Finset.mem_univ i, Nat.pos_of_ne_zero hi⟩)
        omega
      obtain ⟨L, hLnodup, hLmem, hLpw⟩ :=
        exists_sorted_distinct_list r hr S fun i hi ↦ (Finset.mem_filter.mp hi).2
      have hLlen : L.length = S.card := by
        rw [← List.toFinset_card_of_nodup hLnodup]
        congr 1; ext i; rw [List.mem_toFinset, hLmem]
      have hLmem' : ∀ i, i ∈ L ↔ 0 < r i := fun i ↦ by rw [hLmem]; simp [S]
      let vExt : (α → Option (Fin k)) → ℚ := fun g ↦
        if h : ∀ x, (g x).isSome then v (fun x ↦ (g x).get (h x)) else 0
      have hvExt_wt : ∀ g, vExt g ≠ 0 → ∀ c, fiberCard g c = Option.elim c 0 r := by
        intro g hg c
        by_cases hsome : ∀ x, (g x).isSome
        · simp only [vExt, dite_eq_left hsome] at hg
          cases c with
          | none =>
            simp only [Option.elim_none, fiberCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro x _ hgx; have := hsome x; rw [hgx] at this; simp at this
          | some i =>
            rw [Option.elim_some, ← hv_wt _ hg i]; simp only [fiberCard]; congr 1; ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hgx := Option.some_get (hsome x)
            exact ⟨fun h ↦ Option.some.inj (hgx.trans h), fun h ↦ h ▸ hgx.symm⟩
        · simp [vExt, hsome] at hg
      let u : (α → Option (Fin k)) → ℚ := peelList L vExt
      have hu_wt : ∀ g, u g ≠ 0 →
          ∀ c, fiberCard g c = Option.elim c L.length (fun j ↦ r j - 1) := fun g hg c ↦ by
        rw [weight_peelList r L hLnodup vExt hvExt_wt g hg c]
        cases c with
        | none => rfl
        | some j =>
          simp only [Option.elim_some]; split_ifs with hj
          · rfl
          · have : r j = 0 := by
              by_contra hne; exact hj ((hLmem' j).mpr (Nat.pos_of_ne_zero hne))
            omega
      have hu_zero : u = 0 := by
        funext g; by_contra hgu
        set A : Finset α := Finset.univ.filter fun x ↦ g x = none
        have hAcard : A.card = S.card := by simpa [fiberCard, hLlen] using hu_wt g hgu none
        let r' : Fin k → ℕ := fun i ↦ r i - 1
        have hr'sum : ∑ i : Fin k, r' i = N - S.card := by
          have hS : S.card = ∑ i : Fin k, if 0 < r i then 1 else 0 := by simp [S, Finset.sum_boole]
          have h1 : ∑ i : Fin k, r' i + S.card = ∑ i : Fin k, r i := by
            rw [hS, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [r']; split_ifs <;> omega
          omega
        let embedA : ({x : α // x ∉ A} → Fin k) → (α → Option (Fin k)) := fun f' x ↦
          if hx : x ∈ A then none else some (f' ⟨x, hx⟩)
        let uA : ({x : α // x ∉ A} → Fin k) → ℚ := fun f' ↦ u (embedA f')
        have huA_wt : ∀ f', uA f' ≠ 0 → ∀ i, fiberCard f' i = r' i := fun f' hf' i ↦ by
          rw [← show fiberCard (embedA f') (some i) = r' i from hu_wt _ hf' (some i)]
          refine Finset.card_bij (fun y _ ↦ y.val) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
          · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            simp [embedA, y.property, hy]
          · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, embedA] at hx
            by_cases hxA : x ∈ A
            · rw [dite_eq_left hxA] at hx; exact absurd hx.symm (Option.some_ne_none _)
            · rw [dite_eq_right hxA] at hx
              exact ⟨⟨x, hxA⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Option.some.inj hx⟩, rfl⟩
        have huA_sum : ∀ c' : {x : α // x ∉ A} → ℕ, IsColAssign r' c' →
            ∑ f' ∈ Finset.univ.filter (fun f' ↦ IsTransverse r' c' f'), uA f' = 0 := fun c' hc' ↦ by
          let c : α → ℕ := fun x ↦ if hx : x ∈ A then 0 else c' ⟨x, hx⟩ + 1
          have hc : IsColAssign r c := fun j ↦ by
            cases j with
            | zero =>
              have h0 : (Finset.univ.filter fun x : α ↦ c x = 0) = A := by
                ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, c]
                split_ifs with hxA <;> simp [hxA]
              rw [h0, hAcard]
            | succ j =>
              have hj : (Finset.univ.filter fun x : α ↦ c x = j + 1).card =
                  (Finset.univ.filter fun y : {x : α // x ∉ A} ↦ c' y = j).card := by
                refine Finset.card_bij (fun x hx ↦ ⟨x, fun hxA ↦ by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and, c,
                      dite_eq_left hxA] at hx
                    omega⟩) ?_ (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
                · intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, c] at hx ⊢
                  split_ifs at hx; omega
                · intro y hy; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
                  exact ⟨y.val, by simp [c, y.property, hy], Subtype.ext rfl⟩
              rw [hj, hc' j]; congr 1; ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, r']; omega
          simp only [uA, u, vExt, embedA]
          simp_rw [peelList_vExt_embedA L A (hAcard.trans hLlen.symm) v]
          rw [sum_peel_transverse_eq hLnodup hLmem' (hAcard.trans hLlen.symm) c' v]
          exact hv_sum c hc
        have huA_zero := ih (N - S.card) (by omega) r'
          (by rw [Fintype.card_subtype_compl, Fintype.card_coe, hcard, hAcard]) hr'sum
          (fun i j hi hij ↦ by dsimp only [r'] at hi hij; exact hr i j (by omega) (by omega))
          uA huA_wt huA_sum
        let f' : {x : α // x ∉ A} → Fin k := fun y ↦ (g y.val).get <| by
          cases hgx : g y.val with
          | none => exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ y.val, hgx⟩) y.property
          | some _ => rfl
        have hgf' : embedA f' = g := funext fun x ↦ by
          by_cases hx : x ∈ A
          · simp only [embedA, dite_eq_left hx]; exact (Finset.mem_filter.mp hx).2.symm
          · simp only [embedA, dite_eq_right hx, f', Option.some_get]
        exact hgu (by simpa [uA, hgf'] using congrFun huA_zero f')
      have hvExt_zero : vExt = 0 := eq_zero_of_normSqFun_eq_zero <| le_antisymm
        ((normSqFun_le_peelList r L hLnodup hLpw (fun i hi ↦ (hLmem' i).mp hi)
          vExt hvExt_wt).trans_eq
          (by rw [show peelList L vExt = 0 from hu_zero]; simp [normSqFun, dotFun]))
        (normSqFun_nonneg vExt)
      funext f
      simpa [vExt] using congrFun hvExt_zero (fun x ↦ some (f x))

end WeightOperators

/-! ### Equivariant tabloid diagonal maps -/

section TabloidDiagonal

variable {R : Type*} [CommRing R]

private noncomputable def tabloidDiagLinearMap {n : ℕ} (μ : n.Partition) :
    (TauCeti.permutationModule (R := R) μ).V ⊗[R] (TauCeti.permutationModule (R := R) μ).V →ₗ[R]
      (TauCeti.permutationModule (R := R) μ).V :=
  let : DecidableEq (Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup μ) := Classical.decEq _
  let b := TauCeti.permutationModuleBasis (R := R) μ
  TensorProduct.lift <|
    b.constr R fun x ↦ b.constr R fun y ↦
      if x = y then MonoidAlgebra.single x (1 : R) else 0

/-- The $\mathfrak{S}_n$-equivariant diagonal contraction
$M^\mu \otimes_R M^\mu \to M^\mu$ on the Young permutation module, sending
$\{t_1\} \otimes \{t_2\}$ to $\{t_1\}$ if $\{t_1\} = \{t_2\}$ and to $0$ otherwise. -/
noncomputable def tabloidDiagMap {n : ℕ} (μ : n.Partition) :
    Representation.IntertwiningMap
      (Representation.tprod (TauCeti.permutationModule (R := R) μ).ρ
        (TauCeti.permutationModule (R := R) μ).ρ)
      (TauCeti.permutationModule (R := R) μ).ρ where
  toLinearMap := tabloidDiagLinearMap (R := R) μ
  isIntertwining' σ := by
    classical
    let b := TauCeti.permutationModuleBasis (R := R) μ
    apply TensorProduct.ext
    apply b.ext; intro x
    apply b.ext; intro y
    have hsmul : ∀ z : Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup μ,
        (TauCeti.permutationModule (R := R) μ).ρ σ (b z) = b (σ • z) := fun z ↦ by
      change (TauCeti.permutationModule (R := R) μ).ρ σ (MonoidAlgebra.single z (1 : R)) =
        MonoidAlgebra.single (σ • z) (1 : R)
      exact Representation.ofMulAction_single σ z (1 : R)
    have hdiag : ∀ u v : Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup μ,
        tabloidDiagLinearMap (R := R) μ (b u ⊗ₜ[R] b v) =
          if u = v then b u else 0 := fun u v ↦ by
      simp only [tabloidDiagLinearMap, TensorProduct.lift.tmul, b, Module.Basis.constr_basis]
      split_ifs <;> rfl
    simp only [LinearMap.compr₂ₛₗ_apply, LinearMap.comp_apply, TensorProduct.mk_apply,
      Representation.tprod_apply, TensorProduct.map_tmul, hsmul, hdiag]
    by_cases hxy : x = y
    · subst hxy; rw [ite_eq_left rfl, ite_eq_left rfl, hsmul x]
    · rw [ite_eq_right hxy, ite_eq_right (fun h ↦ hxy (MulAction.injective σ h)), map_zero]

/-- Unfolding identity for `tabloidDiagMap` on underlying linear maps. -/
theorem tabloidDiagMap_def {n : ℕ} (μ : n.Partition) :
    (tabloidDiagMap (R := R) μ).toLinearMap =
      let : DecidableEq (Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup μ) := Classical.decEq _
      let b := TauCeti.permutationModuleBasis (R := R) μ
      TensorProduct.lift <|
        b.constr R fun x ↦ b.constr R fun y ↦
          if x = y then MonoidAlgebra.single x (1 : R) else 0 :=
  (rfl)

/-- On pure tensors of tabloid basis vectors, `tabloidDiagMap` keeps matching tabloids and
annihilates distinct pairs. -/
@[simp]
theorem tabloidDiagMap_single_tmul_single {n : ℕ} (μ : n.Partition)
    [DecidableEq (Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup μ)]
    (x y : Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup μ) :
    tabloidDiagMap (R := R) μ
        (MonoidAlgebra.single x (1 : R) ⊗ₜ[R] MonoidAlgebra.single y (1 : R)) =
      if x = y then MonoidAlgebra.single x (1 : R) else 0 := by
  classical
  change tabloidDiagLinearMap (R := R) μ
      (TauCeti.permutationModuleBasis (R := R) μ x ⊗ₜ[R]
        TauCeti.permutationModuleBasis (R := R) μ y) = _
  simp only [tabloidDiagLinearMap, TensorProduct.lift.tmul, Module.Basis.constr_basis]
  split_ifs <;> rfl

private noncomputable def tprodIntertwiningMap {k G V₁ V₂ W₁ W₂ : Type*}
    [CommSemiring k] [Monoid G]
    [AddCommMonoid V₁] [Module k V₁] [AddCommMonoid V₂] [Module k V₂]
    [AddCommMonoid W₁] [Module k W₁] [AddCommMonoid W₂] [Module k W₂]
    {ρ₁ : Representation k G V₁} {ρ₂ : Representation k G V₂}
    {σ₁ : Representation k G W₁} {σ₂ : Representation k G W₂}
    (f : Representation.IntertwiningMap ρ₁ σ₁)
    (g : Representation.IntertwiningMap ρ₂ σ₂) :
    Representation.IntertwiningMap (Representation.tprod ρ₁ ρ₂) (Representation.tprod σ₁ σ₂) where
  toLinearMap := TensorProduct.map f.toLinearMap g.toLinearMap
  isIntertwining' γ := by
    apply TensorProduct.ext'
    intro v₁ v₂
    simp only [LinearMap.comp_apply, Representation.tprod_apply, TensorProduct.map_tmul]
    exact congrArg₂ (· ⊗ₜ[k] ·) (LinearMap.congr_fun (f.isIntertwining' γ) v₁)
      (LinearMap.congr_fun (g.isIntertwining' γ) v₂)

/-- The $\mathfrak{S}_{|D|}$-equivariant diagonal contraction
$S^D \otimes_R S^D \to M^{\mathrm{shape}(D)}$ obtained by restricting `tabloidDiagMap` to the
Specht subrepresentation of a Young diagram $D$. -/
noncomputable def spechtSubrepresentationDiagMap (D : YoungDiagram) :
    Representation.IntertwiningMap
      (Representation.tprod (TauCeti.spechtSubrepresentation (R := R) D).toRepresentation
        (TauCeti.spechtSubrepresentation (R := R) D).toRepresentation)
      (TauCeti.permutationModule (R := R) (TauCeti.shapePartition D)).ρ :=
  (tabloidDiagMap (R := R) (TauCeti.shapePartition D)).comp
    (tprodIntertwiningMap
      (TauCeti.spechtSubrepresentation (R := R) D).subtype
      (TauCeti.spechtSubrepresentation (R := R) D).subtype)

/-- Evaluating `spechtSubrepresentationDiagMap` on a pure tensor applies `tabloidDiagMap` to the
underlying elements of $M^{\mathrm{shape}(D)}$. -/
@[simp]
theorem spechtSubrepresentationDiagMap_apply_tmul (D : YoungDiagram)
    (v w : (TauCeti.spechtSubrepresentation (R := R) D).toSubmodule) :
    spechtSubrepresentationDiagMap (R := R) D (v ⊗ₜ[R] w) =
      tabloidDiagMap (R := R) (TauCeti.shapePartition D) ((v : _) ⊗ₜ[R] (w : _)) := by
  simp [spechtSubrepresentationDiagMap, tprodIntertwiningMap]

/-- **Polytabloid diagonal formula**: for any Young tableau $t$ of shape $D$, the diagonal
contraction sends $e_t \otimes e_t$ to the unsigned sum of all tabloids in the column-group orbit
of $\{t\}$. -/
theorem spechtSubrepresentationDiagMap_polytabloid {D : YoungDiagram} (t : TauCeti.YoungTableau D)
    [Fintype (TauCeti.YoungTableau.colSubgroup t)] :
    spechtSubrepresentationDiagMap (R := R) D
        (⟨TauCeti.YoungTableau.polytabloid (R := R) t,
            TauCeti.polytabloid_mem_spechtSubrepresentation t⟩ ⊗ₜ[R]
          ⟨TauCeti.YoungTableau.polytabloid (R := R) t,
            TauCeti.polytabloid_mem_spechtSubrepresentation t⟩) =
      ∑ q : TauCeti.YoungTableau.colSubgroup t,
        MonoidAlgebra.single
          ((q : Equiv.Perm (Fin D.card)) • TauCeti.YoungTableau.tabloid t) (1 : R) := by
  classical
  rw [spechtSubrepresentationDiagMap_apply_tmul]
  dsimp only
  rw [TauCeti.YoungTableau.polytabloid_eq_sum]
  simp only [TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) fun q _ ↦ ?_
  simp only [TensorProduct.tmul_sum, map_sum, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
    map_smul]
  rw [Finset.sum_eq_single q]
  · rw [tabloidDiagMap_single_tmul_single, ite_eq_left rfl, smul_smul, ← Int.cast_mul,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one, one_smul]
  · intro r _ hrq
    have hne : (q : Equiv.Perm (Fin D.card)) • TauCeti.YoungTableau.tabloid t ≠
        (r : Equiv.Perm (Fin D.card)) • TauCeti.YoungTableau.tabloid t :=
      fun h ↦ hrq (TauCeti.YoungTableau.smul_tabloid_injective t h).symm
    rw [tabloidDiagMap_single_tmul_single, ite_eq_right hne, smul_zero, smul_zero]
  · intro hq; simp at hq

private noncomputable def permModShapeEquivAux {n : ℕ}
    (D : YoungDiagram) (hc : D.card = n) (μ : n.Partition) (hμ : D.toPartition hc = μ) :
    Representation.Equiv
      ((TauCeti.permutationModule (R := R) (TauCeti.shapePartition D)).ρ.comp
        (finCongr hc.symm).permCongrHom.toMonoidHom)
      (TauCeti.permutationModule (R := R) μ).ρ := by
  subst hc
  rw [TauCeti.toPartition_eq_shapePartition] at hμ
  subst hμ
  exact Representation.Equiv.mk (LinearEquiv.refl R _) fun g ↦ LinearMap.ext fun v ↦ by
    change (TauCeti.permutationModule (R := R) (TauCeti.shapePartition D)).ρ
        ((finCongr rfl).permCongrHom g) v =
      (TauCeti.permutationModule (R := R) (TauCeti.shapePartition D)).ρ g v
    have h : (finCongr (rfl : D.card = D.card)).permCongrHom g = g := by ext x; rfl
    rw [h]

/-- The $\mathfrak{S}_n$-equivariant diagonal contraction
$S^\mu \otimes_R S^\mu \to M^\mu$ on the partition-indexed Specht module `TauCeti.spechtModule`. -/
noncomputable def spechtTensorDiagMap {n : ℕ} (μ : n.Partition) :
    Representation.IntertwiningMap
      (Representation.tprod (TauCeti.spechtModule (R := R) μ).ρ
        (TauCeti.spechtModule (R := R) μ).ρ)
      (TauCeti.permutationModule (R := R) μ).ρ where
  toLinearMap :=
    (permModShapeEquivAux (R := R) (YoungDiagram.ofPartition μ)
        (YoungDiagram.card_ofPartition μ) μ YoungDiagram.toPartition_ofPartition).toLinearMap ∘ₗ
      (spechtSubrepresentationDiagMap (R := R) (YoungDiagram.ofPartition μ)).toLinearMap
  isIntertwining' σ := by
    let e := permModShapeEquivAux (R := R) (YoungDiagram.ofPartition μ)
      (YoungDiagram.card_ofPartition μ) μ YoungDiagram.toPartition_ofPartition
    let φ := (finCongr (YoungDiagram.card_ofPartition μ).symm).permCongrHom.toMonoidHom
    apply LinearMap.ext
    intro v
    change e (spechtSubrepresentationDiagMap (R := R) (YoungDiagram.ofPartition μ)
        ((Representation.tprod (TauCeti.spechtModule (R := R) μ).ρ
          (TauCeti.spechtModule (R := R) μ).ρ) σ v)) =
      (TauCeti.permutationModule (R := R) μ).ρ σ
        (e (spechtSubrepresentationDiagMap (R := R) (YoungDiagram.ofPartition μ) v))
    have h1 := LinearMap.congr_fun
      ((spechtSubrepresentationDiagMap (R := R) (YoungDiagram.ofPartition μ)).isIntertwining' (φ σ))
      v
    have h2 := LinearMap.congr_fun (e.isIntertwining' σ)
      (spechtSubrepresentationDiagMap (R := R) (YoungDiagram.ofPartition μ) v)
    exact (congrArg e h1).trans h2

end TabloidDiagonal

/-! ### Rational surjectivity for distinct-part partitions -/

section Surjectivity

private def tableauRowFun {D : YoungDiagram} (t : TauCeti.YoungTableau D) :
    Fin D.card → Fin (D.colLen 0) :=
  fun x ↦ ⟨TauCeti.YoungTableau.rowIndex t x, TauCeti.YoungTableau.rowIndex_lt_colLen_zero t x⟩

private lemma exists_tableau_with_colIndex {D : YoungDiagram} {c : Fin D.card → ℕ}
    (hc : IsColAssign (fun i : Fin (D.colLen 0) ↦ D.rowLen i) c) :
    ∃ t : TauCeti.YoungTableau D, TauCeti.YoungTableau.colIndex t = c := by
  classical
  have hcol : ∀ j : ℕ, (Finset.univ.filter fun x : Fin D.card ↦ c x = j).card = D.colLen j := by
    intro j; rw [hc j]
    have hbij : (Finset.univ.filter fun i : Fin (D.colLen 0) ↦ j < D.rowLen i).card =
        (Finset.range (D.colLen j)).card := by
      refine Finset.card_bij (fun i _ ↦ (i : ℕ)) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_range.mpr
          (YoungDiagram.mem_iff_lt_colLen.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hi))
      · intro i hi
        have hlt : i < D.colLen j := Finset.mem_range.mp hi
        exact ⟨⟨i, hlt.trans_le (D.colLen_anti 0 j (Nat.zero_le j))⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt)⟩, rfl⟩
    rw [hbij, Finset.card_range]
  let eCol (j : ℕ) : {x : Fin D.card // c x = j} ≃ ↥(D.col j) :=
    (Fintype.card_eq.mp (by rw [Fintype.card_subtype, hcol j, Fintype.card_coe,
      ← YoungDiagram.colLen_eq_card])).some
  let eCod : (Σ j : ℕ, ↥(D.col j)) ≃ ↥D.cells :=
    { toFun := fun ⟨_, cell⟩ ↦
        ⟨cell.val, (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_col_iff.mp cell.property).1⟩
      invFun := fun cell ↦
        ⟨cell.val.2, ⟨cell.val, YoungDiagram.mem_col_iff.mpr
          ⟨(YoungDiagram.mem_cells _).mp cell.property, rfl⟩⟩⟩
      left_inv := fun ⟨j, cell⟩ ↦ by
        rcases cell with ⟨⟨a, b⟩, hmem⟩
        have hb : b = j := (YoungDiagram.mem_col_iff.mp hmem).2
        subst hb; rfl
      right_inv := fun _ ↦ rfl }
  let e : Fin D.card ≃ ↥D.cells :=
    (Equiv.sigmaFiberEquiv c).symm.trans ((Equiv.sigmaCongrRight eCol).trans eCod)
  refine ⟨e.symm, funext fun x ↦ ?_⟩
  rw [TauCeti.YoungTableau.colIndex_def, Equiv.symm_symm]
  exact (YoungDiagram.mem_col_iff.mp (eCol (c x) ⟨x, rfl⟩).property).2

private lemma sum_colSubgroup_eq_sum_transverse {D : YoungDiagram}
    (t : TauCeti.YoungTableau D) [Fintype (TauCeti.YoungTableau.colSubgroup t)]
    (v : (Fin D.card → Fin (D.colLen 0)) → ℚ) :
    (∑ q : TauCeti.YoungTableau.colSubgroup t,
        v (tableauRowFun (TauCeti.YoungTableau.relabel (q : Equiv.Perm (Fin D.card)) t))) =
      ∑ f ∈ Finset.univ.filter
          (fun f ↦ IsTransverse (fun i : Fin (D.colLen 0) ↦ D.rowLen i)
            (TauCeti.YoungTableau.colIndex t) f), v f := by
  classical
  refine Finset.sum_nbij
    (fun q : TauCeti.YoungTableau.colSubgroup t ↦
      tableauRowFun (TauCeti.YoungTableau.relabel (q : Equiv.Perm (Fin D.card)) t))
    ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro q _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hcolq : ∀ x, TauCeti.YoungTableau.colIndex
        (TauCeti.YoungTableau.relabel (q : Equiv.Perm (Fin D.card)) t) x =
        TauCeti.YoungTableau.colIndex t x := fun x ↦ by
      rw [TauCeti.YoungTableau.colIndex_relabel]
      exact TauCeti.YoungTableau.mem_colSubgroup.mp (inv_mem q.property) x
    refine ⟨fun x ↦ by rw [← hcolq x]; exact TauCeti.YoungTableau.colIndex_lt_rowLen _ x,
      fun x y hxy hfxy ↦ TauCeti.YoungTableau.rowIndex_colIndex_injective _
        (Prod.ext (congrArg Fin.val hfxy) ((hcolq x).trans (hxy.trans (hcolq y).symm)))⟩
  · intro q₁ _ q₂ _ heq
    have hrow : TauCeti.YoungTableau.rowIndex
          (TauCeti.YoungTableau.relabel (q₁ : Equiv.Perm (Fin D.card)) t) =
        TauCeti.YoungTableau.rowIndex
          (TauCeti.YoungTableau.relabel (q₂ : Equiv.Perm (Fin D.card)) t) :=
      funext fun x ↦ congrArg Fin.val (congrFun heq x)
    have htab := TauCeti.YoungTableau.tabloid_eq_iff_rowIndex_eq.mpr hrow
    rw [TauCeti.YoungTableau.tabloid_relabel, TauCeti.YoungTableau.tabloid_relabel] at htab
    exact TauCeti.YoungTableau.smul_tabloid_injective t htab
  · intro f hf
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    let fwd : Fin D.card → ↥D.cells := fun x ↦
      ⟨((f x : ℕ), TauCeti.YoungTableau.colIndex t x),
        (YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_rowLen.mpr (hf.1 x))⟩
    have hfwd_bij : Function.Bijective fwd := (Fintype.bijective_iff_injective_and_card fwd).mpr
      ⟨fun x y h ↦ by
          have hp := congrArg Subtype.val h; rw [Prod.mk.injEq] at hp
          exact hf.2 x y hp.2 (Fin.ext hp.1),
        by rw [Fintype.card_fin, Fintype.card_coe]⟩
    let s : TauCeti.YoungTableau D := (Equiv.ofBijective fwd hfwd_bij).symm
    obtain ⟨σ, hσ⟩ := TauCeti.YoungTableau.exists_relabel_eq t s
    have hσ_mem : σ ∈ TauCeti.YoungTableau.colSubgroup t := inv_mem_iff.mp <|
      TauCeti.YoungTableau.mem_colSubgroup.mpr fun x ↦ by
        have h1 := TauCeti.YoungTableau.colIndex_relabel σ t x
        rw [hσ] at h1
        exact h1.symm.trans (by rw [TauCeti.YoungTableau.colIndex_def]; rfl)
    refine ⟨⟨σ, hσ_mem⟩, Finset.mem_coe.mpr (Finset.mem_univ _), funext fun x ↦ Fin.ext ?_⟩
    dsimp only [tableauRowFun]
    rw [hσ, TauCeti.YoungTableau.rowIndex_def]
    rfl

/-- **Rational surjectivity on a Young diagram with distinct row lengths**: if the shape partition
of $D$ has pairwise distinct parts, then `spechtSubrepresentationDiagMap` is surjective over
$\mathbb{Q}$. -/
theorem spechtSubrepresentationDiagMap_surjective_of_nodup {D : YoungDiagram}
    (hD : (TauCeti.shapePartition D).parts.Nodup) :
    Function.Surjective (spechtSubrepresentationDiagMap (R := ℚ) D) := by
  classical
  let Ψ := spechtSubrepresentationDiagMap (R := ℚ) D
  change Function.Surjective Ψ.toLinearMap
  rw [← LinearMap.range_eq_top]
  by_contra hlt
  have hex : ∃ w, w ∉ LinearMap.range Ψ.toLinearMap := by
    by_contra h; push Not at h; exact hlt (eq_top_iff.mpr fun w _ ↦ h w)
  obtain ⟨w₀, hw₀⟩ := hex
  let y := (LinearMap.range Ψ.toLinearMap).mkQ w₀
  have hy : y ≠ 0 := fun h0 ↦ hw₀ <| by
    rwa [← Submodule.ker_mkQ (LinearMap.range Ψ.toLinearMap), LinearMap.mem_ker]
  let ray := LinearMap.toSpanSingleton ℚ _ y
  obtain ⟨ret, hret⟩ := LinearMap.exists_leftInverse_of_injective ray
    (LinearMap.ker_eq_bot'.mpr fun a ha ↦ (smul_eq_zero.mp ha).resolve_right hy)
  let φ : (TauCeti.permutationModule (R := ℚ) (TauCeti.shapePartition D)).V →ₗ[ℚ] ℚ :=
    ret.comp (LinearMap.range Ψ.toLinearMap).mkQ
  have hφ_ne : φ ≠ 0 := fun h0 ↦ one_ne_zero <| calc
    (1 : ℚ) = ret (ray 1) := (LinearMap.congr_fun hret 1).symm
    _ = φ w₀ := by simp [φ, ray, y]
    _ = 0 := by rw [h0]; rfl
  let r : Fin (D.colLen 0) → ℕ := fun i ↦ D.rowLen i
  have hr_sum : ∑ i : Fin (D.colLen 0), r i = D.card := by
    rw [Fin.sum_univ_eq_sum_range D.rowLen]
    exact (YoungDiagram.card_eq_sum_range_rowLen D le_rfl).symm
  have hr_inj : ∀ i j : Fin (D.colLen 0), 0 < r i → r i = r j → i = j := fun i j _ hij ↦ by
    have hnodup : D.rowLens.Nodup := Multiset.coe_nodup.mp (TauCeti.shapePartition_parts D ▸ hD)
    have hi : (i : ℕ) < D.rowLens.length := by rw [YoungDiagram.length_rowLens]; exact i.isLt
    have hj : (j : ℕ) < D.rowLens.length := by rw [YoungDiagram.length_rowLens]; exact j.isLt
    have hget : D.rowLens[(i : ℕ)] = D.rowLens[(j : ℕ)] := by
      have hgi : D.rowLens.get ⟨i.val, hi⟩ = D.rowLen i.val := YoungDiagram.get_rowLens
      have hgj : D.rowLens.get ⟨j.val, hj⟩ = D.rowLen j.val := YoungDiagram.get_rowLens
      simpa only [List.get_eq_getElem] using hgi.trans (hij.trans hgj.symm)
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).mp hget)
  let v : (Fin D.card → Fin (D.colLen 0)) → ℚ := fun f ↦
    if h : ∃ t : TauCeti.YoungTableau D, tableauRowFun t = f then
      φ (MonoidAlgebra.single (TauCeti.YoungTableau.tabloid h.choose) (1 : ℚ))
    else 0
  have hv_tab : ∀ t : TauCeti.YoungTableau D,
      v (tableauRowFun t) = φ (MonoidAlgebra.single (TauCeti.YoungTableau.tabloid t) (1 : ℚ)) := by
    intro t
    have hex : ∃ s : TauCeti.YoungTableau D, tableauRowFun s = tableauRowFun t := ⟨t, rfl⟩
    simp only [v, dite_eq_left hex]
    rw [TauCeti.YoungTableau.tabloid_eq_iff_rowIndex_eq.mpr
      (funext fun x ↦ congrArg Fin.val (congrFun hex.choose_spec x))]
  have hv_wt : ∀ f, v f ≠ 0 → ∀ i, fiberCard f i = r i := fun f hf i ↦ by
    by_cases hex : ∃ t : TauCeti.YoungTableau D, tableauRowFun t = f
    · obtain ⟨t, rfl⟩ := hex
      have hset : (Finset.univ.filter fun x ↦ tableauRowFun t x = i) =
          (Finset.univ.filter fun x ↦ TauCeti.YoungTableau.rowIndex t x = i) := by
        ext x; simp [tableauRowFun, Fin.ext_iff]
      simp only [fiberCard, hset]; exact TauCeti.YoungTableau.card_filter_rowIndex_eq t i
    · simp [v, hex] at hf
  have hv_sum : ∀ c : Fin D.card → ℕ, IsColAssign r c →
      ∑ f ∈ Finset.univ.filter (fun f ↦ IsTransverse r c f), v f = 0 := fun c hc ↦ by
    obtain ⟨t, rfl⟩ := exists_tableau_with_colIndex hc
    rw [← sum_colSubgroup_eq_sum_transverse t v]
    simp_rw [hv_tab, TauCeti.YoungTableau.tabloid_relabel, ← map_sum,
      ← spechtSubrepresentationDiagMap_polytabloid (R := ℚ) t]
    let eT : (TauCeti.spechtSubrepresentation (R := ℚ) D).toSubmodule :=
      ⟨TauCeti.YoungTableau.polytabloid (R := ℚ) t,
        TauCeti.polytabloid_mem_spechtSubrepresentation t⟩
    have hmk0 : (LinearMap.range Ψ.toLinearMap).mkQ (Ψ (eT ⊗ₜ[ℚ] eT)) = 0 := by
      rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
      exact LinearMap.mem_range_self _ (eT ⊗ₜ[ℚ] eT)
    change ret ((LinearMap.range Ψ.toLinearMap).mkQ (Ψ (eT ⊗ₜ[ℚ] eT))) = 0
    rw [hmk0, map_zero]
  have hv0 := eq_zero_of_sum_transverse_eq_zero D.card r (Fintype.card_fin D.card) hr_sum hr_inj
    v hv_wt fun c hc ↦ by convert hv_sum c hc
  apply hφ_ne
  apply (TauCeti.permutationModuleBasis (R := ℚ) (TauCeti.shapePartition D)).ext
  intro X
  obtain ⟨t, rfl⟩ := TauCeti.YoungTableau.tabloid_surjective X
  change φ (MonoidAlgebra.single (TauCeti.YoungTableau.tabloid t) (1 : ℚ)) = 0
  rw [← hv_tab t, hv0]; rfl

/-- **Rational surjectivity for distinct-part partitions**: if `μ : n.Partition` has pairwise
distinct parts (`μ.parts.Nodup`), then the equivariant diagonal map
$S^\mu \otimes_{\mathbb{Q}} S^\mu \to M^\mu$ is surjective. -/
theorem spechtTensorDiagMap_surjective_of_nodup {n : ℕ} {μ : n.Partition} (hμ : μ.parts.Nodup) :
    Function.Surjective (spechtTensorDiagMap (R := ℚ) μ) := by
  have hD : (TauCeti.shapePartition (YoungDiagram.ofPartition μ)).parts.Nodup := by
    rw [TauCeti.shapePartition_parts, YoungDiagram.rowLens_ofPartition_eq_sort_parts,
      Multiset.sort_eq]
    exact hμ
  exact (permModShapeEquivAux (R := ℚ) (YoungDiagram.ofPartition μ)
    (YoungDiagram.card_ofPartition μ) μ YoungDiagram.toPartition_ofPartition)
    |>.toLinearEquiv.surjective.comp (spechtSubrepresentationDiagMap_surjective_of_nodup hD)

end Surjectivity

/-! ### Maschke splitting, Kostka lower bound, and Kronecker positivity -/

section KroneckerPositivity

private theorem exists_rightInverse_intertwiningMap_of_surjective
    {k G V W : Type*} [Field k] [CharZero k] [Group G] [Finite G]
    [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρ : Representation k G V} {σ : Representation k G W}
    (f : Representation.IntertwiningMap ρ σ) (hf : Function.Surjective f) :
    ∃ s : Representation.IntertwiningMap σ ρ, f.comp s = Representation.IntertwiningMap.id σ := by
  let : Fintype G := Fintype.ofFinite G
  obtain ⟨s₀, hs₀⟩ := LinearMap.exists_rightInverse_of_surjective f.toLinearMap
    (LinearMap.range_eq_top.mpr hf)
  have hcard : (Fintype.card G : k) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let sLin : W →ₗ[k] V :=
    (Fintype.card G : k)⁻¹ • ∑ g : G, (ρ g⁻¹).comp (s₀.comp (σ g))
  let s : Representation.IntertwiningMap σ ρ :=
    { toLinearMap := sLin
      isIntertwining' := fun h ↦ by
        ext w
        simp only [LinearMap.comp_apply, sLin, LinearMap.smul_apply, LinearMap.sum_apply,
          map_smul, map_sum]
        congr 1
        refine (Equiv.sum_comp (Equiv.mulRight h⁻¹)
          (fun g : G ↦ ρ g⁻¹ (s₀ (σ g (σ h w))))).symm.trans ?_
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        change ρ (g * h⁻¹)⁻¹ (s₀ (σ (g * h⁻¹) (σ h w))) = ρ h (ρ g⁻¹ (s₀ (σ g w)))
        have h1 : (g * h⁻¹)⁻¹ = h * g⁻¹ := by group
        have h2 : σ (g * h⁻¹) (σ h w) = σ g w := by
          rw [← mul_apply_eq_comp, ← map_mul, mul_assoc, inv_mul_cancel, mul_one]
        rw [h1, h2, map_mul, mul_apply_eq_comp] }
  refine ⟨s, Representation.IntertwiningMap.ext <| LinearMap.ext fun w ↦ ?_⟩
  change f (sLin w) = w
  simp only [sLin, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_smul,
    map_sum]
  have hterm : ∀ g : G, f (ρ g⁻¹ (s₀ (σ g w))) = w := fun g ↦ by
    have hcomm : f (ρ g⁻¹ (s₀ (σ g w))) = σ g⁻¹ (f (s₀ (σ g w))) :=
      LinearMap.congr_fun (f.isIntertwining' g⁻¹) (s₀ (σ g w))
    have hfs : f (s₀ (σ g w)) = σ g w := LinearMap.congr_fun hs₀ (σ g w)
    rw [hcomm, hfs, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
    inv_mul_cancel₀ hcard, one_smul]

/-- **Equivariant splitting of $S^\mu \otimes_{\mathbb{Q}} S^\mu \twoheadrightarrow M^\mu$**:
when `μ : n.Partition` has distinct parts, `spechtTensorDiagMap` admits an
$\mathfrak{S}_n$-equivariant section $s \colon M^\mu \hookrightarrow S^\mu \otimes_{\mathbb{Q}}
S^\mu$. -/
theorem exists_section_spechtTensorDiagMap_of_nodup {n : ℕ} {μ : n.Partition}
    (hμ : μ.parts.Nodup) :
    ∃ s : Representation.IntertwiningMap (TauCeti.permutationModule (R := ℚ) μ).ρ
        (Representation.tprod (TauCeti.spechtModule (R := ℚ) μ).ρ
          (TauCeti.spechtModule (R := ℚ) μ).ρ),
      (spechtTensorDiagMap (R := ℚ) μ).comp s = Representation.IntertwiningMap.id _ ∧
        Function.Injective s := by
  obtain ⟨s, hs⟩ := exists_rightInverse_intertwiningMap_of_surjective
    (spechtTensorDiagMap (R := ℚ) μ) (spechtTensorDiagMap_surjective_of_nodup hμ)
  refine ⟨s, hs, fun x y hxy ↦ ?_⟩
  have h := congrArg (spechtTensorDiagMap (R := ℚ) μ) hxy
  simpa only [← Representation.IntertwiningMap.comp_apply, hs,
    Representation.IntertwiningMap.id_apply] using h

/-- **Kostka lower bound on self-Kronecker coefficients**: if `μ : n.Partition` has distinct parts,
then for every partition `ν : n.Partition`, $K_{\nu\mu} \le g_{\mu,\mu,\nu}$. -/
theorem kostkaNumber_le_spechtKroneckerCoeff_self {n : ℕ} {μ : n.Partition}
    (hμ : μ.parts.Nodup) (ν : n.Partition) :
    TauCeti.kostkaNumber ν μ ≤ TauCeti.spechtKroneckerCoeff μ μ ν := by
  obtain ⟨s, hs, _⟩ := exists_section_spechtTensorDiagMap_of_nodup hμ
  let postComp :
      Representation.IntertwiningMap (TauCeti.spechtModule (R := ℚ) ν).ρ
        (TauCeti.permutationModule (R := ℚ) μ).ρ →ₗ[ℚ]
      Representation.IntertwiningMap (TauCeti.spechtModule (R := ℚ) ν).ρ
        (Representation.tprod (TauCeti.spechtModule (R := ℚ) μ).ρ
          (TauCeti.spechtModule (R := ℚ) μ).ρ) :=
    { toFun := fun g ↦ s.comp g
      map_add' := fun _ _ ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦
        map_add s _ _
      map_smul' := fun _ _ ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦
        map_smul s _ _ }
  have hinj : Function.Injective postComp := fun g₁ g₂ h ↦ by
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    have hv : spechtTensorDiagMap (R := ℚ) μ (s (g₁ v)) =
        spechtTensorDiagMap (R := ℚ) μ (s (g₂ v)) :=
      congrArg (fun f : Representation.IntertwiningMap _ _ ↦ spechtTensorDiagMap (R := ℚ) μ (f v)) h
    have h1 : spechtTensorDiagMap (R := ℚ) μ (s (g₁ v)) = g₁ v :=
      LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap hs) (g₁ v)
    have h2 : spechtTensorDiagMap (R := ℚ) μ (s (g₂ v)) = g₂ v :=
      LinearMap.congr_fun (congrArg Representation.IntertwiningMap.toLinearMap hs) (g₂ v)
    exact h1.symm.trans (hv.trans h2)
  have hle : Module.finrank ℚ
        (Representation.IntertwiningMap (TauCeti.spechtModule (R := ℚ) ν).ρ
          (TauCeti.permutationModule (R := ℚ) μ).ρ) ≤
      TauCeti.spechtKroneckerCoeff μ μ ν := by
    rw [TauCeti.spechtKroneckerCoeff_def]
    exact LinearMap.finrank_le_finrank_of_injective hinj
  have hkostka : Module.finrank ℚ
        (Representation.IntertwiningMap (TauCeti.spechtModule (R := ℚ) ν).ρ
          (TauCeti.permutationModule (R := ℚ) μ).ρ) =
      TauCeti.kostkaNumber ν μ := by
    obtain ⟨D, hc, rfl⟩ : ∃ (D : YoungDiagram) (hc : D.card = n), D.toPartition hc = ν :=
      ⟨YoungDiagram.ofPartition ν, YoungDiagram.card_ofPartition ν,
        YoungDiagram.toPartition_ofPartition⟩
    subst hc
    rw [TauCeti.toPartition_eq_shapePartition, ← TauCeti.spechtMultiplicity_eq_kostkaNumber D μ,
      TauCeti.spechtMultiplicity_def]
    let e : Representation.Equiv (TauCeti.spechtModule (R := ℚ) (TauCeti.shapePartition D)).ρ
        (TauCeti.spechtSubrepresentation (R := ℚ) D).toRepresentation :=
      (TauCeti.spechtSubrepresentationCongr (R := ℚ) (TauCeti.ofPartition_shapePartition D)
        (YoungDiagram.card_ofPartition (TauCeti.shapePartition D)).symm rfl).trans
        (Representation.Equiv.mk (LinearEquiv.refl ℚ _) fun g ↦ LinearMap.ext fun v ↦ by
          change (TauCeti.spechtSubrepresentation (R := ℚ) D).toRepresentation
              ((finCongr rfl).permCongrHom g) v =
            (TauCeti.spechtSubrepresentation (R := ℚ) D).toRepresentation g v
          have h : (finCongr (rfl : D.card = D.card)).permCongrHom g = g := by ext x; rfl
          rw [h])
    let eHom :
        Representation.IntertwiningMap (TauCeti.spechtModule (R := ℚ) (TauCeti.shapePartition D)).ρ
          (TauCeti.permutationModule (R := ℚ) μ).ρ ≃ₗ[ℚ]
        Representation.IntertwiningMap (TauCeti.spechtSubrepresentation (R := ℚ) D).toRepresentation
          (TauCeti.permutationModule (R := ℚ) μ).ρ :=
      { toFun := fun g ↦ g.comp e.symm.toIntertwiningMap
        invFun := fun g ↦ g.comp e.toIntertwiningMap
        map_add' := fun _ _ ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦ rfl
        map_smul' := fun _ _ ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦ rfl
        left_inv := fun g ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun v ↦
          congrArg g (e.symm_apply_apply v)
        right_inv := fun g ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun v ↦
          congrArg g (e.apply_symm_apply v) }
    exact eHom.finrank_eq
  omega

/-- **Distinct-part Kronecker positivity (Ikenmeyer)**: if `μ : n.Partition` has pairwise distinct
parts and `ν.Dominates μ`, then the Kronecker coefficient $g_{\mu,\mu,\nu}$ is strictly
positive. -/
theorem spechtKroneckerCoeff_self_pos_of_nodup {n : ℕ} {μ ν : n.Partition}
    (hμ : μ.parts.Nodup) (hdom : ν.Dominates μ) :
    0 < TauCeti.spechtKroneckerCoeff μ μ ν :=
  (TauCeti.kostkaNumber_pos_of_dominates hdom).trans_le
    (kostkaNumber_le_spechtKroneckerCoeff_self hμ ν)

/-- **Conjugate form of distinct-part Kronecker positivity**: if `μ : n.Partition` has distinct
parts and `ν.Dominates μ`, then $g_{\mu',\mu',\nu} > 0$. -/
theorem spechtKroneckerCoeff_conjugate_self_pos_of_nodup {n : ℕ} {μ ν : n.Partition}
    (hμ : μ.parts.Nodup) (hdom : ν.Dominates μ) :
    0 < TauCeti.spechtKroneckerCoeff μ.conjugate μ.conjugate ν := by
  rw [TauCeti.spechtKroneckerCoeff_conjugate_left_mid]
  exact spechtKroneckerCoeff_self_pos_of_nodup hμ hdom

end KroneckerPositivity

/-! ### Base change to characteristic-zero fields and equivariant embeddings -/

section BaseChangeEmbeddings

private noncomputable def baseChangeTprodEquiv {K L G V W : Type*}
    [CommRing K] [CommRing L] [Algebra K L] [Monoid G]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (ρ : Representation K G V) (σ : Representation K G W) :
    Representation.Equiv
      (Representation.baseChange L (Representation.tprod ρ σ))
      (Representation.tprod (Representation.baseChange L ρ) (Representation.baseChange L σ)) :=
  Representation.Equiv.mk (TensorProduct.AlgebraTensorModule.distribBaseChange K L V W) fun g ↦ by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul a x =>
      induction x using TensorProduct.inductionOn with
      | tmul p q =>
        simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
            Representation.baseChange_apply,
          Representation.tprod_apply, LinearMap.baseChange_tmul, TensorProduct.map_tmul,
          TensorProduct.AlgebraTensorModule.distribBaseChange_tmul]
      | add p q hp hq =>
        simp only [TensorProduct.tmul_add, map_add] at hp hq ⊢; rw [hp, hq]
    | add x y hx hy =>
      simp only [map_add] at hx hy ⊢; rw [hx, hy]

/-- **Base-change invariance of Kronecker multiplicities**: over any characteristic-zero field $K$,
the intertwiner dimension
$\dim_K \mathrm{Hom}_{K[\mathfrak{S}_n]}(S^\nu_K, S^\lambda_K \otimes_K S^\mu_K)$ equals the
rational Kronecker coefficient $g_{\lambda,\mu,\nu}$. -/
theorem finrank_intertwiningMap_spechtModuleBaseChange_tprod
    (K : Type*) [Field K] [CharZero K] {n : ℕ} (lam μ ν : n.Partition) :
    Module.finrank K
        (Representation.IntertwiningMap (TauCeti.spechtModuleBaseChange K ν).ρ
          (Representation.tprod (TauCeti.spechtModuleBaseChange K lam).ρ
            (TauCeti.spechtModuleBaseChange K μ).ρ)) =
      TauCeti.spechtKroneckerCoeff lam μ ν := by
  rw [TauCeti.spechtModuleBaseChange_def, TauCeti.spechtModuleBaseChange_def,
    TauCeti.spechtModuleBaseChange_def]
  let e := baseChangeTprodEquiv (L := K)
    (TauCeti.spechtModule (R := ℚ) lam).ρ (TauCeti.spechtModule (R := ℚ) μ).ρ
  let eHom :
      Representation.IntertwiningMap
        (Representation.baseChange K (TauCeti.spechtModule (R := ℚ) ν).ρ)
        (Representation.tprod
          (Representation.baseChange K (TauCeti.spechtModule (R := ℚ) lam).ρ)
          (Representation.baseChange K (TauCeti.spechtModule (R := ℚ) μ).ρ)) ≃ₗ[K]
      Representation.IntertwiningMap
        (Representation.baseChange K (TauCeti.spechtModule (R := ℚ) ν).ρ)
        (Representation.baseChange K
          (Representation.tprod (TauCeti.spechtModule (R := ℚ) lam).ρ
            (TauCeti.spechtModule (R := ℚ) μ).ρ)) :=
    { toFun := fun g ↦ e.symm.toIntertwiningMap.comp g
      invFun := fun g ↦ e.toIntertwiningMap.comp g
      map_add' := fun _ _ ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦
        map_add e.symm _ _
      map_smul' := fun _ _ ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun _ ↦
        map_smul e.symm _ _
      left_inv := fun g ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun v ↦
        e.apply_symm_apply (g v)
      right_inv := fun g ↦ Representation.IntertwiningMap.ext <| LinearMap.ext fun v ↦
        e.symm_apply_apply (g v) }
  change Module.finrank K
      (Representation.IntertwiningMap
        (Representation.baseChange K (TauCeti.spechtModule (R := ℚ) ν).ρ)
        (Representation.tprod
          (Representation.baseChange K (TauCeti.spechtModule (R := ℚ) lam).ρ)
          (Representation.baseChange K (TauCeti.spechtModule (R := ℚ) μ).ρ))) = _
  rw [eHom.finrank_eq, Representation.finrank_intertwiningMap_baseChange,
    TauCeti.spechtKroneckerCoeff_def]

/-- **Rational Specht embedding**: if `μ : n.Partition` has distinct parts and `ν.Dominates μ`,
then there is an injective $\mathfrak{S}_n$-equivariant map
$S^\nu \hookrightarrow S^\mu \otimes_{\mathbb{Q}} S^\mu$. -/
theorem exists_injective_spechtModule_tprod_self_of_nodup {n : ℕ} {μ ν : n.Partition}
    (hμ : μ.parts.Nodup) (hdom : ν.Dominates μ) :
    ∃ f : Representation.IntertwiningMap (TauCeti.spechtModule (R := ℚ) ν).ρ
        (Representation.tprod (TauCeti.spechtModule (R := ℚ) μ).ρ
          (TauCeti.spechtModule (R := ℚ) μ).ρ),
      Function.Injective f := by
  have hpos : 0 < Module.finrank ℚ
      (Representation.IntertwiningMap (TauCeti.spechtModule (R := ℚ) ν).ρ
        (Representation.tprod (TauCeti.spechtModule (R := ℚ) μ).ρ
          (TauCeti.spechtModule (R := ℚ) μ).ρ)) := by
    rw [← TauCeti.spechtKroneckerCoeff_def]
    exact spechtKroneckerCoeff_self_pos_of_nodup hμ hdom
  have : Nontrivial (Representation.IntertwiningMap (TauCeti.spechtModule (R := ℚ) ν).ρ
      (Representation.tprod (TauCeti.spechtModule (R := ℚ) μ).ρ
        (TauCeti.spechtModule (R := ℚ) μ).ρ)) :=
    Module.nontrivial_of_finrank_pos hpos
  obtain ⟨f, hf⟩ := exists_ne (0 : Representation.IntertwiningMap
      (TauCeti.spechtModule (R := ℚ) ν).ρ
      (Representation.tprod (TauCeti.spechtModule (R := ℚ) μ).ρ
        (TauCeti.spechtModule (R := ℚ) μ).ρ))
  exact ⟨f, (Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf⟩

/-- **Characteristic-zero Specht embedding**: over any field $K$ of characteristic zero, if
`μ : n.Partition` has distinct parts and `ν.Dominates μ`, then `TauCeti.spechtModuleBaseChange K ν`
embeds equivariantly into the tensor square of `TauCeti.spechtModuleBaseChange K μ`. -/
theorem exists_injective_spechtModuleBaseChange_tprod_self_of_nodup
    (K : Type*) [Field K] [CharZero K] {n : ℕ} {μ ν : n.Partition}
    (hμ : μ.parts.Nodup) (hdom : ν.Dominates μ) :
    ∃ f : Representation.IntertwiningMap (TauCeti.spechtModuleBaseChange K ν).ρ
        (Representation.tprod (TauCeti.spechtModuleBaseChange K μ).ρ
          (TauCeti.spechtModuleBaseChange K μ).ρ),
      Function.Injective f := by
  rw [TauCeti.spechtModuleBaseChange_def, TauCeti.spechtModuleBaseChange_def]
  obtain ⟨f, hf⟩ := exists_injective_spechtModule_tprod_self_of_nodup hμ hdom
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective f.toLinearMap
    (LinearMap.ker_eq_bot.mpr hf)
  let e := baseChangeTprodEquiv (L := K)
    (TauCeti.spechtModule (R := ℚ) μ).ρ (TauCeti.spechtModule (R := ℚ) μ).ρ
  let fK : Representation.IntertwiningMap
      (Representation.baseChange K (TauCeti.spechtModule (R := ℚ) ν).ρ)
      (Representation.tprod
        (Representation.baseChange K (TauCeti.spechtModule (R := ℚ) μ).ρ)
        (Representation.baseChange K (TauCeti.spechtModule (R := ℚ) μ).ρ)) :=
    e.toIntertwiningMap.comp (f.baseChange K)
  refine ⟨fK, e.toLinearEquiv.injective.comp fun x y hxy ↦ ?_⟩
  have hcomp : ∀ z, (r.baseChange K) ((f.baseChange K) z) = z := fun z ↦
    TensorProduct.inductionOn (motive := fun z ↦ (r.baseChange K) ((f.baseChange K) z) = z) z
      (fun a v ↦ by
        have hrv : r (f v) = v := LinearMap.congr_fun hr v
        rw [Representation.IntertwiningMap.baseChange_tmul, LinearMap.baseChange_tmul, hrv])
      (fun u v hu hv ↦ by simp only [map_add, hu, hv])
  have hxy' : (f.baseChange K) x = (f.baseChange K) y := hxy
  simpa only [hcomp] using congrArg (r.baseChange K) hxy'

/-- **Complex Specht embedding**: if `μ : n.Partition` has distinct parts and `ν.Dominates μ`,
then `TauCeti.spechtModuleℂ ν` embeds $\mathfrak{S}_n$-equivariantly into
`TauCeti.spechtModuleℂ μ ⊗ TauCeti.spechtModuleℂ μ`. -/
theorem exists_injective_spechtModuleℂ_tprod_self_of_nodup {n : ℕ} {μ ν : n.Partition}
    (hμ : μ.parts.Nodup) (hdom : ν.Dominates μ) :
    ∃ f : Representation.IntertwiningMap (TauCeti.spechtModuleℂ ν).ρ
        (Representation.tprod (TauCeti.spechtModuleℂ μ).ρ (TauCeti.spechtModuleℂ μ).ρ),
      Function.Injective f := by
  have h := exists_injective_spechtModuleBaseChange_tprod_self_of_nodup ℂ hμ hdom
  rw [TauCeti.spechtModuleBaseChange_def, TauCeti.spechtModuleBaseChange_def] at h
  rw [TauCeti.spechtModuleℂ_def, TauCeti.spechtModuleℂ_def]
  exact h

end BaseChangeEmbeddings

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Non-vacuity witness at $n = 3$**: the staircase partition $\mu = (2, 1) \vdash 3$ has
distinct parts, is dominated by $\nu = (3)$ and by itself, and satisfies
$g_{(2,1),(2,1),(3)} > 0$ and $g_{(2,1),(2,1),(2,1)} > 0$. -/
theorem distinctPartKronecker_witness_three :
    let μ := TauCeti.Nat.Partition.singletonSecondRow 1
    let ν := Nat.Partition.indiscrete 3
    μ.parts.Nodup ∧ ν.Dominates μ ∧
      0 < TauCeti.spechtKroneckerCoeff μ μ ν ∧
      0 < TauCeti.spechtKroneckerCoeff μ μ μ := by
  let μ := TauCeti.Nat.Partition.singletonSecondRow 1
  let ν := Nat.Partition.indiscrete 3
  have hnodup : μ.parts.Nodup := by
    rw [← Multiset.sort_eq μ.parts (· ≥ ·), TauCeti.Nat.Partition.sort_parts_singletonSecondRow 1]
    decide
  have hdom : ν.Dominates μ := by
    rw [← YoungDiagram.dominates_ofPartition_iff, YoungDiagram.dominates_iff]
    intro k
    rcases k with _ | k
    · simp
    · have hν : ∑ i ∈ Finset.range (k + 1), (YoungDiagram.ofPartition ν).rowLen i = 3 := by
        rw [← YoungDiagram.card_eq_sum_range_rowLen (YoungDiagram.ofPartition ν)
            ((YoungDiagram.colLen_ofPartition_indiscrete_le_one 3).trans (Nat.succ_pos k)),
          YoungDiagram.card_ofPartition]
      have hμ_le : ∑ i ∈ Finset.range (k + 1), (YoungDiagram.ofPartition μ).rowLen i ≤ 3 := calc
        ∑ i ∈ Finset.range (k + 1), (YoungDiagram.ofPartition μ).rowLen i
            ≤ ∑ i ∈ Finset.range (max (k + 1) ((YoungDiagram.ofPartition μ).colLen 0)),
                (YoungDiagram.ofPartition μ).rowLen i :=
              Finset.sum_le_sum_of_subset (Finset.range_mono (le_max_left _ _))
        _ = (YoungDiagram.ofPartition μ).card :=
            (YoungDiagram.card_eq_sum_range_rowLen _ (le_max_right _ _)).symm
        _ = 3 := YoungDiagram.card_ofPartition μ
      omega
  exact ⟨hnodup, hdom, spechtKroneckerCoeff_self_pos_of_nodup hnodup hdom,
    spechtKroneckerCoeff_self_pos_of_nodup hnodup (Nat.Partition.dominates_refl μ)⟩

/-- **Sharpness counterexample at $n = 2$**: the distinct-parts hypothesis is essential, since
$\mu = (1, 1) \vdash 2$ satisfies $\mu \unrhd \mu$ yet $g_{(1,1),(1,1),(1,1)} = 0$. -/
theorem distinctPartKronecker_sharpness_two :
    let μ := TauCeti.Nat.Partition.ones 2
    ¬ μ.parts.Nodup ∧ μ.Dominates μ ∧ TauCeti.spechtKroneckerCoeff μ μ μ = 0 := by
  let μ := TauCeti.Nat.Partition.ones 2
  have hnot : ¬ μ.parts.Nodup := by
    rw [TauCeti.Nat.Partition.ones_parts]; decide
  have hzero : TauCeti.spechtKroneckerCoeff μ μ μ = 0 := by
    rw [TauCeti.spechtKroneckerCoeff_ones_left]
    have hne : μ.conjugate ≠ μ := fun h ↦ by
      have hp := congrArg (fun p : Nat.Partition 2 ↦ p.parts.card) h
      have h1 : μ.parts.card = 2 := by rw [TauCeti.Nat.Partition.ones_parts]; simp
      have h2 : μ.conjugate.parts.card = 1 := by
        rw [← YoungDiagram.colLen_zero_ofPartition, YoungDiagram.ofPartition_conjugate,
          YoungDiagram.colLen_transpose]
        have hle : (YoungDiagram.ofPartition μ).rowLen 0 ≤ 1 :=
          YoungDiagram.rowLen_ofPartition_ones_le_one 2 0
        have hpos : 0 < (YoungDiagram.ofPartition μ).rowLen 0 :=
          YoungDiagram.mem_iff_lt_rowLen.mp <| YoungDiagram.mem_iff_lt_colLen.mpr <| by
            rw [YoungDiagram.colLen_zero_ofPartition, h1]; omega
        omega
      omega
    exact ite_eq_right hne
  exact ⟨hnot, Nat.Partition.dominates_refl μ, hzero⟩

end Witnesses

end RepresentationTheory.SymmetricGroup
