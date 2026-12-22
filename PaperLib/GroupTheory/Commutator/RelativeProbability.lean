module

public import PaperLib.GroupTheory.Commutator.CommutingProbability
public import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# Relative and Multiple Element Commutativity Degrees

For a finite group `G` and subgroups `H K : Subgroup G`, the relative commutativity degree
`Group.relCommProb H K` measures the probability that a uniformly random pair `(h, k) : H × K`
commutes (`⁅(h : G), (k : G)⁆ = 1`). More generally, for `n : ℕ`, the multiple relative
commutativity degree `Group.multRelCommProb n H K` measures the probability that a uniformly
random tuple `(f, k) : (Fin n → H) × K` satisfies the left-normed iterated commutator relation
`Group.iteratedElemCommutator n (fun i ↦ (f i : G)) (k : G) = 1`.

## Main declarations

- **Left-normed iterated commutators**:
  `Group.leftIteratedComm`, `Group.leftIteratedComm_zero`, `Group.leftIteratedComm_succ`,
  `Group.leftIteratedComm_one`, `Group.leftIteratedComm_snoc`, `MonoidHom.map_leftIteratedComm`,
  `Group.iteratedElemCommutator`, `Group.iteratedElemCommutator_zero`,
  `Group.iteratedElemCommutator_one`, `Group.iteratedElemCommutator_succ`,
  `Group.iteratedElemCommutator_snoc`, `Group.iteratedElemCommutator_one_right`,
  `MonoidHom.map_iteratedElemCommutator`, `Subgroup.leftIteratedComm`,
  `Subgroup.leftIteratedComm_zero`, `Subgroup.leftIteratedComm_succ`,
  `Subgroup.leftIteratedComm_one`, `Subgroup.leftIteratedComm_snoc`,
  `Subgroup.map_leftIteratedComm`, `Subgroup.iteratedCommutator`,
  `Subgroup.iteratedCommutator_zero`, `Subgroup.iteratedCommutator_one`,
  `Subgroup.iteratedCommutator_succ`, `Subgroup.iteratedCommutator_snoc`,
  `Subgroup.iteratedCommutator_bot_right`, `Subgroup.iteratedCommutator_eq_bot_of_snoc`,
  `Subgroup.iteratedCommutator_comm_one`, `Subgroup.map_iteratedCommutator`,
  `Group.leftIteratedComm_mem_leftIteratedComm`,
  `Group.iteratedElemCommutator_mem_iteratedCommutator`,
  `Subgroup.iteratedCommutator_const_eq_bot_iff`,
  `Subgroup.iteratedCommutator_prod`, `Subgroup.iteratedCommutator_prod_eq_bot_iff`,
  `Subgroup.iteratedCommutator_pi_eq_bot_iff`.
- **Relative and multiple relative commutativity degrees**:
  `Group.relCommProb`, `Group.relCommProb_def`, `Group.relCommProb_pos`,
  `Group.relCommProb_nonneg`, `Group.relCommProb_le_one`, `Group.relCommProb_comm`,
  `Group.relCommProb_top_top_eq_commProb`, `Group.relCommProb_eq_one_iff`,
  `Group.relCommProb_bot_left`, `Group.relCommProb_bot_right`, `Group.relCommProb_eq_one`,
  `Group.relCommProb_congr`, `Group.card_mul_relCommProb_eq_sum_natCard_centralizer`,
  `Group.multRelCommProb`, `Group.multRelCommProb_def`, `Group.multRelCommProb_pos`,
  `Group.multRelCommProb_nonneg`, `Group.multRelCommProb_le_one`,
  `Group.multRelCommProb_zero`, `Group.multRelCommProb_one_eq_relCommProb`,
  `Group.multRelCommProb_bot_right`, `Group.multRelCommProb_eq_one_iff`,
  `Group.card_pow_le_card_pow_succ_mul_multRelCommProb`, `Group.multRelCommProb_congr`.
- **Finite-group witnesses**:
  `Multiplicative.relCommProb_zmod_two`, `DihedralGroup.relCommProb_top_top_three`.

## References

* Rashid Rezaei, Francesco G. Russo, *Bounds for the relative n-th nilpotency degree in compact
  groups*, arXiv:0910.4716 (2009) (source licensed under CC BY 3.0).
-/

@[expose] public section

open scoped BigOperators commutatorElement

/-! ### Left-normed iterated element and subgroup commutators -/

section IteratedCommutator

variable {G : Type*} [Group G]

namespace Group

/-- Left-normed iterated element commutator of a nonempty tuple `f : Fin (n + 1) → G`,
defined by `[x₀] = x₀` and `[x₀, ..., x_{n+1}] = ⁅[x₀, ..., x_n], x_{n+1}⁆`. -/
def leftIteratedComm : (n : ℕ) → (Fin (n + 1) → G) → G
  | 0, f => f 0
  | n + 1, f => ⁅leftIteratedComm n (Fin.init f), f (Fin.last (n + 1))⁆

/-- Base case `n = 0` of `Group.leftIteratedComm`. -/
@[simp]
theorem leftIteratedComm_zero (f : Fin 1 → G) : leftIteratedComm 0 f = f 0 := rfl

/-- Recursive unfolding of `Group.leftIteratedComm` at `n + 1`. -/
theorem leftIteratedComm_succ (n : ℕ) (f : Fin (n + 2) → G) :
    leftIteratedComm (n + 1) f = ⁅leftIteratedComm n (Fin.init f), f (Fin.last (n + 1))⁆ := rfl

/-- Case `n = 1` of `Group.leftIteratedComm`. -/
@[simp]
theorem leftIteratedComm_one (f : Fin 2 → G) : leftIteratedComm 1 f = ⁅f 0, f 1⁆ := rfl

/-- Appending `g` via `Fin.snoc` extends `Group.leftIteratedComm` on the right by `⁅·, g⁆`. -/
@[simp]
theorem leftIteratedComm_snoc (n : ℕ) (f : Fin (n + 1) → G) (g : G) :
    leftIteratedComm (n + 1) (Fin.snoc f g) = ⁅leftIteratedComm n f, g⁆ := by
  rw [leftIteratedComm_succ, Fin.init_snoc, Fin.snoc_last]

/-- Left-normed iterated element commutator `[f 0, ..., f (n - 1), k]`, equal to `k` when `n = 0`
and `⁅Group.leftIteratedComm n f, k⁆` at `n + 1`. -/
def iteratedElemCommutator : (n : ℕ) → (Fin n → G) → G → G
  | 0, _, k => k
  | n + 1, f, k => ⁅leftIteratedComm n f, k⁆

/-- Base case `n = 0` of `Group.iteratedElemCommutator`. -/
@[simp]
theorem iteratedElemCommutator_zero (f : Fin 0 → G) (k : G) :
    iteratedElemCommutator 0 f k = k := rfl

/-- Case `n = 1` of `Group.iteratedElemCommutator`. -/
@[simp]
theorem iteratedElemCommutator_one (f : Fin 1 → G) (k : G) :
    iteratedElemCommutator 1 f k = ⁅f 0, k⁆ := rfl

/-- Recursive unfolding of `Group.iteratedElemCommutator` at `n + 1`. -/
theorem iteratedElemCommutator_succ (n : ℕ) (f : Fin (n + 1) → G) (k : G) :
    iteratedElemCommutator (n + 1) f k = ⁅leftIteratedComm n f, k⁆ := rfl

/-- Appending `x` to `f` via `Fin.snoc` shifts `Group.iteratedElemCommutator` inward. -/
@[simp]
theorem iteratedElemCommutator_snoc :
    ∀ (n : ℕ) (f : Fin n → G) (x k : G),
      iteratedElemCommutator (n + 1) (Fin.snoc f x) k = ⁅iteratedElemCommutator n f x, k⁆
  | 0, f, x, k => by
      rw [iteratedElemCommutator_one, iteratedElemCommutator_zero, ← Fin.last_zero, Fin.snoc_last]
  | n + 1, f, x, k => by
      rw [iteratedElemCommutator_succ, leftIteratedComm_snoc, iteratedElemCommutator_succ]

/-- When the rightmost entry is `1`, `Group.iteratedElemCommutator` vanishes to `1`. -/
@[simp]
theorem iteratedElemCommutator_one_right :
    ∀ (n : ℕ) (f : Fin n → G), iteratedElemCommutator n f 1 = 1
  | 0, _ => rfl
  | _ + 1, _ => commutatorElement_one_right _

end Group

namespace MonoidHom

/-- Monoid homomorphisms preserve `Group.leftIteratedComm`. -/
@[simp]
theorem map_leftIteratedComm {H F : Type*} [Group H] [FunLike F G H] [MonoidHomClass F G H]
    (φ : F) (n : ℕ) (f : Fin (n + 1) → G) :
    φ (Group.leftIteratedComm n f) = Group.leftIteratedComm n (fun i ↦ φ (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Group.leftIteratedComm_succ, map_commutatorElement, ih, Group.leftIteratedComm_succ]
      rfl

/-- Monoid homomorphisms preserve `Group.iteratedElemCommutator`. -/
@[simp]
theorem map_iteratedElemCommutator {H F : Type*} [Group H] [FunLike F G H] [MonoidHomClass F G H]
    (φ : F) (n : ℕ) (f : Fin n → G) (k : G) :
    φ (Group.iteratedElemCommutator n f k) =
      Group.iteratedElemCommutator n (fun i ↦ φ (f i)) (φ k) := by
  cases n with
  | zero => rfl
  | succ n =>
      rw [Group.iteratedElemCommutator_succ, map_commutatorElement, map_leftIteratedComm,
        Group.iteratedElemCommutator_succ]

end MonoidHom

namespace Subgroup

/-- Left-normed iterated subgroup commutator of `L : Fin (n + 1) → Subgroup G`, defined by
`[H₀] = H₀` and `[H₀, ..., H_{n+1}] = ⁅[H₀, ..., H_n], H_{n+1}⁆`. -/
def leftIteratedComm : (n : ℕ) → (Fin (n + 1) → Subgroup G) → Subgroup G
  | 0, L => L 0
  | n + 1, L => ⁅leftIteratedComm n (Fin.init L), L (Fin.last (n + 1))⁆

/-- Base case `n = 0` of `Subgroup.leftIteratedComm`. -/
@[simp]
theorem leftIteratedComm_zero (L : Fin 1 → Subgroup G) : leftIteratedComm 0 L = L 0 := rfl

/-- Recursive unfolding of `Subgroup.leftIteratedComm` at `n + 1`. -/
theorem leftIteratedComm_succ (n : ℕ) (L : Fin (n + 2) → Subgroup G) :
    leftIteratedComm (n + 1) L = ⁅leftIteratedComm n (Fin.init L), L (Fin.last (n + 1))⁆ := rfl

/-- Case `n = 1` of `Subgroup.leftIteratedComm`. -/
@[simp]
theorem leftIteratedComm_one (L : Fin 2 → Subgroup G) : leftIteratedComm 1 L = ⁅L 0, L 1⁆ := rfl

/-- Appending `H` via `Fin.snoc` extends `Subgroup.leftIteratedComm` on the right by `⁅·, H⁆`. -/
@[simp]
theorem leftIteratedComm_snoc (n : ℕ) (L : Fin (n + 1) → Subgroup G) (H : Subgroup G) :
    leftIteratedComm (n + 1) (Fin.snoc L H) = ⁅leftIteratedComm n L, H⁆ := by
  rw [leftIteratedComm_succ, Fin.init_snoc, Fin.snoc_last]

/-- Monoid homomorphisms commute with `Subgroup.leftIteratedComm` via `Subgroup.map`. -/
theorem map_leftIteratedComm {H : Type*} [Group H] (φ : G →* H) (n : ℕ)
    (L : Fin (n + 1) → Subgroup G) :
    (leftIteratedComm n L).map φ = leftIteratedComm n (fun i ↦ (L i).map φ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [leftIteratedComm_succ, Subgroup.map_commutator, ih, leftIteratedComm_succ]
      rfl

/-- Left-normed iterated subgroup commutator `[L 0, ..., L (n - 1), K]`, equal to `K` when `n = 0`
and `⁅Subgroup.leftIteratedComm n L, K⁆` at `n + 1`. -/
def iteratedCommutator : (n : ℕ) → (Fin n → Subgroup G) → Subgroup G → Subgroup G
  | 0, _, K => K
  | n + 1, L, K => ⁅leftIteratedComm n L, K⁆

/-- Base case `n = 0` of `Subgroup.iteratedCommutator`. -/
@[simp]
theorem iteratedCommutator_zero (L : Fin 0 → Subgroup G) (K : Subgroup G) :
    iteratedCommutator 0 L K = K := rfl

/-- Case `n = 1` of `Subgroup.iteratedCommutator`. -/
@[simp]
theorem iteratedCommutator_one (L : Fin 1 → Subgroup G) (K : Subgroup G) :
    iteratedCommutator 1 L K = ⁅L 0, K⁆ := rfl

/-- Recursive unfolding of `Subgroup.iteratedCommutator` at `n + 1`. -/
theorem iteratedCommutator_succ (n : ℕ) (L : Fin (n + 1) → Subgroup G) (K : Subgroup G) :
    iteratedCommutator (n + 1) L K = ⁅leftIteratedComm n L, K⁆ := rfl

/-- Appending `H` to `L` via `Fin.snoc` shifts `Subgroup.iteratedCommutator` inward. -/
@[simp]
theorem iteratedCommutator_snoc :
    ∀ (n : ℕ) (L : Fin n → Subgroup G) (H K : Subgroup G),
      iteratedCommutator (n + 1) (Fin.snoc L H) K = ⁅iteratedCommutator n L H, K⁆
  | 0, L, H, K => by
      rw [iteratedCommutator_one, iteratedCommutator_zero, ← Fin.last_zero, Fin.snoc_last]
  | n + 1, L, H, K => by
      rw [iteratedCommutator_succ, leftIteratedComm_snoc, iteratedCommutator_succ]

/-- When the rightmost subgroup is `⊥`, `Subgroup.iteratedCommutator` is `⊥`. -/
@[simp]
theorem iteratedCommutator_bot_right :
    ∀ (n : ℕ) (L : Fin n → Subgroup G), iteratedCommutator n L ⊥ = ⊥
  | 0, _ => rfl
  | _ + 1, _ => Subgroup.commutator_bot_right _

/-- If `iteratedCommutator n L H = ⊥`, then `iteratedCommutator (n + 1) (Fin.snoc L H) K = ⊥`. -/
theorem iteratedCommutator_eq_bot_of_snoc {n : ℕ} {L : Fin n → Subgroup G} {H K : Subgroup G}
    (h : iteratedCommutator n L H = ⊥) :
    iteratedCommutator (n + 1) (Fin.snoc L H) K = ⊥ := by
  rw [iteratedCommutator_snoc, h, Subgroup.commutator_bot_left]

/-- Symmetry of triviality for length-`1` iterated subgroup commutators. -/
theorem iteratedCommutator_comm_one (H K : Subgroup G) :
    iteratedCommutator 1 (fun _ ↦ H) K = ⊥ ↔ iteratedCommutator 1 (fun _ ↦ K) H = ⊥ := by
  simp only [iteratedCommutator_one, Subgroup.commutator_comm H K]

/-- Monoid homomorphisms commute with `Subgroup.iteratedCommutator` via `Subgroup.map`. -/
theorem map_iteratedCommutator {H : Type*} [Group H] (φ : G →* H) (n : ℕ)
    (L : Fin n → Subgroup G) (K : Subgroup G) :
    (iteratedCommutator n L K).map φ =
      iteratedCommutator n (fun i ↦ (L i).map φ) (K.map φ) := by
  cases n with
  | zero => rfl
  | succ n =>
      rw [iteratedCommutator_succ, Subgroup.map_commutator, map_leftIteratedComm,
        iteratedCommutator_succ]

end Subgroup

namespace Group

/-- Every left-normed iterated element commutator of entries in `L i` lies in
`Subgroup.leftIteratedComm n L`. -/
theorem leftIteratedComm_mem_leftIteratedComm :
    ∀ {n : ℕ} {L : Fin (n + 1) → Subgroup G} {f : Fin (n + 1) → G},
      (∀ i, f i ∈ L i) → leftIteratedComm n f ∈ Subgroup.leftIteratedComm n L
  | 0, _, _, hf => hf 0
  | n + 1, L, f, hf =>
      Subgroup.commutator_mem_commutator
        (leftIteratedComm_mem_leftIteratedComm (L := Fin.init L) (f := Fin.init f)
          fun i ↦ hf i.castSucc)
        (hf (Fin.last (n + 1)))

/-- Every left-normed iterated element commutator `iteratedElemCommutator n f k` with `f i ∈ L i`
and `k ∈ K` lies in `Subgroup.iteratedCommutator n L K`. -/
theorem iteratedElemCommutator_mem_iteratedCommutator :
    ∀ {n : ℕ} {L : Fin n → Subgroup G} {K : Subgroup G} {f : Fin n → G} {k : G},
      (∀ i, f i ∈ L i) → k ∈ K →
        iteratedElemCommutator n f k ∈ Subgroup.iteratedCommutator n L K
  | 0, _, _, _, _, _, hk => hk
  | _ + 1, _, _, _, _, hf, hk =>
      Subgroup.commutator_mem_commutator (leftIteratedComm_mem_leftIteratedComm hf) hk

end Group

private lemma leftIteratedComm_const_le :
    ∀ (m : ℕ) (H : Subgroup G), Subgroup.leftIteratedComm m (fun _ ↦ H) ≤ H
  | 0, _ => le_rfl
  | m + 1, H => Subgroup.commutator_le_of_le (leftIteratedComm_const_le m H) le_rfl

private lemma leftIteratedComm_const_le_of_mem :
    ∀ {m : ℕ} {H N : Subgroup G},
      (∀ f : Fin (m + 1) → H, Group.leftIteratedComm m (fun i ↦ (f i : G)) ∈ N) →
        Subgroup.leftIteratedComm m (fun _ ↦ H) ≤ N
  | 0, H, _, h => fun x hx ↦ h fun _ ↦ ⟨x, hx⟩
  | m + 1, H, N, h => by
      let N' : Subgroup G :=
        { carrier := { u : G | u ∈ H ∧ ∀ g ∈ H, ∀ z ∈ H, g * ⁅u, z⁆ * g⁻¹ ∈ N }
          one_mem' := ⟨H.one_mem, fun _ _ _ _ ↦ by simp [N.one_mem]⟩
          mul_mem' := fun {u₁ u₂} hu₁ hu₂ ↦ ⟨H.mul_mem hu₁.1 hu₂.1, fun g hg z hz ↦ by
            have hmul : g * ⁅u₁ * u₂, z⁆ * g⁻¹ =
                ((g * u₁) * ⁅u₂, z⁆ * (g * u₁)⁻¹) * (g * ⁅u₁, z⁆ * g⁻¹) := by
              simp [commutatorElement_def, mul_assoc]
            rw [hmul]
            exact N.mul_mem (hu₂.2 (g * u₁) (H.mul_mem hg hu₁.1) z hz) (hu₁.2 g hg z hz)⟩
          inv_mem' := fun {u} hu ↦ ⟨H.inv_mem hu.1, fun g hg z hz ↦ by
            have hinv : g * ⁅u⁻¹, z⁆ * g⁻¹ = ((g * u⁻¹) * ⁅u, z⁆ * (g * u⁻¹)⁻¹)⁻¹ := by
              simp [commutatorElement_def, mul_assoc]
            rw [hinv]
            exact N.inv_mem (hu.2 (g * u⁻¹) (H.mul_mem hg (H.inv_mem hu.1)) z hz)⟩ }
      have hN' : ∀ f : Fin (m + 1) → H, Group.leftIteratedComm m (fun i ↦ (f i : G)) ∈ N' := by
        intro f
        refine ⟨leftIteratedComm_const_le m H
          (Group.leftIteratedComm_mem_leftIteratedComm (L := fun _ ↦ H) fun i ↦ (f i).property),
          fun g hg z hz ↦ ?_⟩
        let φ := (MulAut.conj g).toMonoidHom
        let f' : Fin (m + 1) → H :=
          fun i ↦ ⟨g * (f i : G) * g⁻¹, H.mul_mem (H.mul_mem hg (f i).property) (H.inv_mem hg)⟩
        let z' : H := ⟨g * z * g⁻¹, H.mul_mem (H.mul_mem hg hz) (H.inv_mem hg)⟩
        have hsnoc : (fun i ↦ (Fin.snoc (α := fun _ ↦ ↥H) f' z' i : G)) =
            Fin.snoc (fun i ↦ (f' i : G)) (z' : G) := by
          ext i
          refine Fin.lastCases ?_ ?_ i <;> simp
        have hconj : g * ⁅Group.leftIteratedComm m (fun i ↦ (f i : G)), z⁆ * g⁻¹ =
            Group.leftIteratedComm (m + 1) (fun i ↦ (Fin.snoc (α := fun _ ↦ ↥H) f' z' i : G)) := by
          rw [hsnoc, Group.leftIteratedComm_snoc]
          change φ ⁅Group.leftIteratedComm m (fun i ↦ (f i : G)), z⁆ = _
          rw [map_commutatorElement, MonoidHom.map_leftIteratedComm]
          rfl
        rw [hconj]
        exact h (Fin.snoc f' z')
      rw [Subgroup.leftIteratedComm_succ, Subgroup.commutator_le]
      intro u hu z hz
      simpa only [one_mul, inv_one, mul_one] using (leftIteratedComm_const_le_of_mem hN' hu).2
        1 H.one_mem z hz

namespace Subgroup

/-- The constant-left iterated subgroup commutator `iteratedCommutator n (fun _ ↦ H) K` vanishes
iff every tuple `(f, k) : (Fin n → H) × K` has trivial iterated element commutator. -/
theorem iteratedCommutator_const_eq_bot_iff (n : ℕ) (H K : Subgroup G) :
    iteratedCommutator n (fun _ ↦ H) K = ⊥ ↔
      ∀ (f : Fin n → H) (k : K),
        Group.iteratedElemCommutator n (fun i ↦ (f i : G)) (k : G) = 1 := by
  refine ⟨fun hbot f k ↦ ?_, fun hall ↦ ?_⟩
  · have hmem := Group.iteratedElemCommutator_mem_iteratedCommutator
      (L := fun _ ↦ H) (K := K) (f := fun i ↦ (f i : G)) (k :=
          (k : G)) (fun i ↦ (f i).property) k.property
    rwa [hbot, Subgroup.mem_bot] at hmem
  · cases n with
    | zero =>
        rw [iteratedCommutator_zero, Subgroup.eq_bot_iff_forall]
        exact fun k hk ↦ hall Fin.elim0 ⟨k, hk⟩
    | succ m =>
        rw [iteratedCommutator_succ, Subgroup.commutator_eq_bot_iff_le_centralizer]
        refine leftIteratedComm_const_le_of_mem fun f ↦ Subgroup.mem_centralizer_iff.mpr ?_
        exact fun k hk ↦ (commutatorElement_eq_one_iff_mul_comm.mp (hall f ⟨k, hk⟩)).symm

private lemma leftIteratedComm_prod {G' : Type*} [Group G'] :
    ∀ (n : ℕ) (L : Fin (n + 1) → Subgroup G) (L' : Fin (n + 1) → Subgroup G'),
      leftIteratedComm n (fun i ↦ (L i).prod (L' i)) =
        (leftIteratedComm n L).prod (leftIteratedComm n L')
  | 0, _, _ => rfl
  | n + 1, L, L' => by
      rw [leftIteratedComm_succ, leftIteratedComm_succ, leftIteratedComm_succ]
      rw [show Fin.init (fun i ↦ (L i).prod (L' i)) =
          fun i ↦ (Fin.init L i).prod (Fin.init L' i) from rfl]
      rw [leftIteratedComm_prod n (Fin.init L) (Fin.init L'), Subgroup.commutator_prod_prod]

/-- Iterated subgroup commutators distribute over binary direct products of subgroups. -/
theorem iteratedCommutator_prod {G' : Type*} [Group G'] :
    ∀ (n : ℕ) (L : Fin n → Subgroup G) (L' : Fin n → Subgroup G')
      (K : Subgroup G) (K' : Subgroup G'),
      iteratedCommutator n (fun i ↦ (L i).prod (L' i)) (K.prod K') =
        (iteratedCommutator n L K).prod (iteratedCommutator n L' K')
  | 0, _, _, _, _ => rfl
  | n + 1, L, L', K, K' => by
      rw [iteratedCommutator_succ, iteratedCommutator_succ, iteratedCommutator_succ,
        leftIteratedComm_prod, Subgroup.commutator_prod_prod]

/-- The iterated subgroup commutator on a binary direct product vanishes iff it vanishes on both
factors. -/
theorem iteratedCommutator_prod_eq_bot_iff {G' : Type*} [Group G'] (n : ℕ)
    (L : Fin n → Subgroup G) (L' : Fin n → Subgroup G') (K : Subgroup G) (K' : Subgroup G') :
    iteratedCommutator n (fun i ↦ (L i).prod (L' i)) (K.prod K') = ⊥ ↔
      iteratedCommutator n L K = ⊥ ∧ iteratedCommutator n L' K' = ⊥ := by
  rw [iteratedCommutator_prod, Subgroup.prod_eq_bot_iff]

private lemma leftIteratedComm_pi_le {ι : Type*} {Gs : ι → Type*} [∀ j, Group (Gs j)] :
    ∀ (n : ℕ) (L : ∀ j, Fin (n + 1) → Subgroup (Gs j)),
      leftIteratedComm n (fun i ↦ Subgroup.pi Set.univ fun j ↦ L j i) ≤
        Subgroup.pi Set.univ fun j ↦ leftIteratedComm n (L j)
  | 0, _ => le_rfl
  | n + 1, L => by
      rw [leftIteratedComm_succ]
      exact (Subgroup.commutator_mono_left
        (leftIteratedComm_pi_le n fun j ↦ Fin.init (L j))).trans (Subgroup.commutator_pi_pi_le _ _)

private lemma map_eval_pi_univ {ι : Type*} {Gs : ι → Type*} [∀ j, Group (Gs j)]
    (H : ∀ j, Subgroup (Gs j)) (j : ι) :
    (Subgroup.pi Set.univ H).map (Pi.evalMonoidHom Gs j) = H j := by
  classical
  refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr fun g hg ↦ hg j trivial) fun x hx ↦
    ⟨Pi.mulSingle j x, (Subgroup.mulSingle_mem_pi j x).mpr fun _ ↦ hx, Pi.mulSingle_eq_same j x⟩

/-- The iterated subgroup commutator on `Subgroup.pi Set.univ` vanishes iff it vanishes in every
coordinate. -/
theorem iteratedCommutator_pi_eq_bot_iff {ι : Type*} {Gs : ι → Type*} [∀ j, Group (Gs j)]
    (n : ℕ) (L : ∀ j, Fin n → Subgroup (Gs j)) (K : ∀ j, Subgroup (Gs j)) :
    iteratedCommutator n (fun i ↦ Subgroup.pi Set.univ fun j ↦ L j i) (Subgroup.pi Set.univ K) =
        ⊥ ↔
      ∀ j, iteratedCommutator n (L j) (K j) = ⊥ := by
  refine ⟨fun hbot j ↦ ?_, fun hall ↦ ?_⟩
  · have hmap := map_iteratedCommutator (Pi.evalMonoidHom Gs j) n
      (fun i ↦ Subgroup.pi Set.univ fun k ↦ L k i) (Subgroup.pi Set.univ K)
    rw [hbot, Subgroup.map_bot] at hmap
    have hL : (fun i ↦ (Subgroup.pi Set.univ fun k ↦ L k i).map (Pi.evalMonoidHom Gs j)) =
        L j := funext fun i ↦ map_eval_pi_univ (fun k ↦ L k i) j
    rw [hL, map_eval_pi_univ] at hmap
    exact hmap.symm
  · have hle : iteratedCommutator n (fun i ↦ Subgroup.pi Set.univ fun j ↦ L j i)
        (Subgroup.pi Set.univ K) ≤ Subgroup.pi Set.univ fun j ↦ iteratedCommutator n (L j) (K j) :=
      match n with
      | 0 => le_rfl
      | m + 1 => (Subgroup.commutator_mono_left (leftIteratedComm_pi_le m L)).trans
          (Subgroup.commutator_pi_pi_le _ _)
    exact le_bot_iff.mp (hle.trans_eq ((Subgroup.pi_eq_bot_iff _).mpr hall))

end Subgroup

end IteratedCommutator

/-! ### Relative and multiple relative commutativity degrees -/

namespace Group

section RelativeProbability

variable {G : Type*} [Group G]

/-- Relative commutativity degree `d(H, K)` of two subgroups `H K : Subgroup G`, defined as the
fraction of pairs `(h, k) : H × K` with `Commute (h : G) (k : G)` (and `0` when infinite). -/
noncomputable def relCommProb (H K : Subgroup G) : ℚ :=
  (Nat.card {p : H × K // Commute (p.1 : G) (p.2 : G)} : ℚ) /
    ((Nat.card H : ℚ) * (Nat.card K : ℚ))

/-- Definitional unfolding of `Group.relCommProb`. -/
theorem relCommProb_def (H K : Subgroup G) :
    relCommProb H K =
      (Nat.card {p : H × K // Commute (p.1 : G) (p.2 : G)} : ℚ) /
        ((Nat.card H : ℚ) * (Nat.card K : ℚ)) := rfl

/-- The relative commutativity degree of any two subgroups of a finite group is positive. -/
theorem relCommProb_pos [Finite G] (H K : Subgroup G) : 0 < relCommProb H K :=
  div_pos (Nat.cast_pos.mpr (Finite.card_pos_iff.mpr ⟨⟨((1 : H), (1 : K)), Commute.one_left _⟩⟩))
    (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos))

/-- The relative commutativity degree of any two subgroups is nonnegative. -/
theorem relCommProb_nonneg (H K : Subgroup G) : 0 ≤ relCommProb H K :=
  div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- The relative commutativity degree of any two subgroups of a finite group is at most `1`. -/
theorem relCommProb_le_one [Finite G] (H K : Subgroup G) : relCommProb H K ≤ 1 := by
  refine div_le_one_of_le₀ ?_ (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  norm_cast
  rw [← Nat.card_prod]
  exact Finite.card_subtype_le _

/-- Symmetry of the relative commutativity degree: `relCommProb H K = relCommProb K H`. -/
theorem relCommProb_comm (H K : Subgroup G) : relCommProb H K = relCommProb K H := by
  have heq : Nat.card {p : H × K // Commute (p.1 : G) (p.2 : G)} =
      Nat.card {p : K × H // Commute (p.1 : G) (p.2 : G)} :=
    Nat.card_congr
      { toFun := fun p ↦ ⟨p.val.swap, p.property.symm⟩, invFun :=
          fun p ↦ ⟨p.val.swap, p.property.symm⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [relCommProb_def, relCommProb_def, heq, mul_comm (Nat.card H : ℚ)]

/-- Relative commutativity degree of `(⊤, ⊤)` coincides with Mathlib's `commProb G`. -/
theorem relCommProb_top_top_eq_commProb :
    relCommProb (⊤ : Subgroup G) (⊤ : Subgroup G) = commProb G := by
  have hnum : Nat.card {p : (⊤ : Subgroup G) × (⊤ : Subgroup G) // Commute (p.1 : G) (p.2 : G)} =
      Nat.card {p : G × G // Commute p.1 p.2} :=
    Nat.card_congr
      { toFun := fun p ↦ ⟨(p.val.1, p.val.2), p.property⟩
        invFun := fun p ↦ ⟨(⟨p.val.1, trivial⟩, ⟨p.val.2, trivial⟩), p.property⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [relCommProb_def, commProb_def, hnum, Nat.card_congr (Subgroup.topEquiv (G := G)).toEquiv, sq]

private lemma natCard_subtype_eq_iff {α : Type*} [Finite α] (P : α → Prop) :
    Nat.card {x : α // P x} = Nat.card α ↔ ∀ x : α, P x := by
  classical
  let _ := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine ⟨fun h x ↦ ?_, fun hall ↦ by simp [hall]⟩
  have huniv : Finset.univ.filter P = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) h.ge
  exact (Finset.mem_filter.mp (huniv ▸ Finset.mem_univ x)).2

/-- Two subgroups `H K : Subgroup G` of a finite group satisfy `relCommProb H K = 1` iff
`⁅H, K⁆ = ⊥`. -/
theorem relCommProb_eq_one_iff [Finite G] (H K : Subgroup G) :
    relCommProb H K = 1 ↔ ⁅H, K⁆ = ⊥ := by
  have hden : (Nat.card H : ℚ) * (Nat.card K : ℚ) ≠ 0 :=
    (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)).ne'
  rw [relCommProb_def, div_eq_one_iff_eq hden, ← Nat.cast_mul, ← Nat.card_prod, Nat.cast_inj,
    natCard_subtype_eq_iff, eq_bot_iff, Subgroup.commutator_le]
  refine ⟨fun h a ha b hb ↦ by
      rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_commute]
      exact h (⟨a, ha⟩, ⟨b, hb⟩),
    fun h ⟨a, b⟩ ↦
      commutatorElement_eq_one_iff_commute.mp <| Subgroup.mem_bot.mp
          (h a.val a.property b.val b.property)⟩

/-- Relative commutativity degree with `⊥` on the left equals `1` in a finite group. -/
@[simp]
theorem relCommProb_bot_left [Finite G] (K : Subgroup G) : relCommProb ⊥ K = 1 :=
  (relCommProb_eq_one_iff ⊥ K).mpr (Subgroup.commutator_bot_left K)

/-- Relative commutativity degree with `⊥` on the right equals `1` in a finite group. -/
@[simp]
theorem relCommProb_bot_right [Finite G] (H : Subgroup G) : relCommProb H ⊥ = 1 :=
  (relCommProb_eq_one_iff H ⊥).mpr (Subgroup.commutator_bot_right H)

/-- In a commutative finite group, every pair of subgroups has relative commutativity degree `1`. -/
theorem relCommProb_eq_one [Finite G] [IsMulCommutative G] (H K : Subgroup G) :
    relCommProb H K = 1 :=
  (relCommProb_eq_one_iff H K).mpr
    (le_bot_iff.mp ((Subgroup.commutator_mono le_top le_top).trans_eq (_root_.commutator_eq_bot G)))

/-- Group isomorphisms preserve `Group.relCommProb` via `Subgroup.map`. -/
theorem relCommProb_congr {G' : Type*} [Group G'] (e : G ≃* G') (H K : Subgroup G) :
    relCommProb (H.map (e : G →* G')) (K.map (e : G →* G')) = relCommProb H K := by
  let eH := e.subgroupMap H
  let eK := e.subgroupMap K
  have hnum : Nat.card {q : H.map (e : G →* G') × K.map (e : G →* G') //
        Commute (q.1 : G') (q.2 : G')} =
      Nat.card {p : H × K // Commute (p.1 : G) (p.2 : G)} := by
    refine Nat.card_congr
      { toFun := fun q ↦ ⟨(eH.symm q.val.1, eK.symm q.val.2), ?_⟩
        invFun := fun p ↦ ⟨(eH p.val.1, eK p.val.2), ?_⟩
        left_inv := fun q ↦ Subtype.ext (Prod.ext (eH.apply_symm_apply _) (eK.apply_symm_apply _))
        right_inv := fun p ↦
          Subtype.ext (Prod.ext (eH.symm_apply_apply _) (eK.symm_apply_apply _)) }
    · simpa [eH, eK, MulEquiv.subgroupMap_symm_apply] using q.property.map e.symm
    · simpa [eH, eK] using p.property.map e
  rw [relCommProb_def, relCommProb_def, hnum, Nat.card_congr eH.symm.toEquiv,
    Nat.card_congr eK.symm.toEquiv]

/-- Centralizer-sum formula for `relCommProb`:
`(Nat.card H : ℚ) * (Nat.card K : ℚ) * relCommProb H K` equals the sum over `h : H` of the
number of elements of `K` centralizing `h`. -/
theorem card_mul_relCommProb_eq_sum_natCard_centralizer [Finite G] (H K : Subgroup G) :
    let _ := Fintype.ofFinite H
    (Nat.card H : ℚ) * (Nat.card K : ℚ) * relCommProb H K =
      ∑ h : H, (Nat.card {k : K // (k : G) ∈ Subgroup.centralizer {(h : G)}} : ℚ) := by
  classical
  let _ := Fintype.ofFinite H
  let _ := Fintype.ofFinite K
  have hden : (Nat.card H : ℚ) * (Nat.card K : ℚ) ≠ 0 :=
    (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_pos.mpr Nat.card_pos)).ne'
  have heqv : {p : H × K // Commute (p.1 : G) (p.2 : G)} ≃
      Σ h : H, {k : K // (k : G) ∈ Subgroup.centralizer {(h : G)}} :=
    { toFun := fun p ↦ ⟨p.val.1, ⟨p.val.2, Subgroup.mem_centralizer_singleton_iff.mpr
        p.property.symm.eq⟩⟩
      invFun := fun q ↦ ⟨(q.1, q.2.val),
          (Subgroup.mem_centralizer_singleton_iff.mp q.2.property).symm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [relCommProb_def, mul_div_cancel₀ _ hden, Nat.card_congr heqv, Nat.card_sigma, Nat.cast_sum]

/-- Multiple relative commutativity degree `d_n(H, K)` of subgroups `H K : Subgroup G`, defined
as the fraction of tuples `(f, k) : (Fin n → H) × K` with
`Group.iteratedElemCommutator n (fun i ↦ (f i : G)) (k : G) = 1` (and `0` when infinite). -/
noncomputable def multRelCommProb (n : ℕ) (H K : Subgroup G) : ℚ :=
  (Nat.card {p : (Fin n → H) × K //
      iteratedElemCommutator n (fun i ↦ (p.1 i : G)) (p.2 : G) = 1} : ℚ) /
    ((Nat.card H : ℚ) ^ n * (Nat.card K : ℚ))

/-- Definitional unfolding of `Group.multRelCommProb`. -/
theorem multRelCommProb_def (n : ℕ) (H K : Subgroup G) :
    multRelCommProb n H K =
      (Nat.card {p : (Fin n → H) × K //
          iteratedElemCommutator n (fun i ↦ (p.1 i : G)) (p.2 : G) = 1} : ℚ) /
        ((Nat.card H : ℚ) ^ n * (Nat.card K : ℚ)) := rfl

/-- The multiple relative commutativity degree is strictly positive on any finite group. -/
theorem multRelCommProb_pos [Finite G] (n : ℕ) (H K : Subgroup G) :
    0 < multRelCommProb n H K :=
  div_pos
    (Nat.cast_pos.mpr
      (Finite.card_pos_iff.mpr
        ⟨⟨((fun _ ↦ (1 : H)), (1 : K)), iteratedElemCommutator_one_right _ _⟩⟩))
    (mul_pos (pow_pos (Nat.cast_pos.mpr Nat.card_pos) n) (Nat.cast_pos.mpr Nat.card_pos))

/-- The multiple relative commutativity degree is nonnegative. -/
theorem multRelCommProb_nonneg (n : ℕ) (H K : Subgroup G) :
    0 ≤ multRelCommProb n H K :=
  div_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) n) (Nat.cast_nonneg _))

/-- The multiple relative commutativity degree is at most `1` on any finite group. -/
theorem multRelCommProb_le_one [Finite G] (n : ℕ) (H K : Subgroup G) :
    multRelCommProb n H K ≤ 1 := by
  refine div_le_one_of_le₀ ?_
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) n) (Nat.cast_nonneg _))
  have hcard : Nat.card ((Fin n → H) × K) = Nat.card H ^ n * Nat.card K := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin]
  norm_cast
  rw [← hcard]
  exact Finite.card_subtype_le fun p : (Fin n → H) × K ↦
    iteratedElemCommutator n (fun i ↦ (p.1 i : G)) (p.2 : G) = 1

/-- At `n = 0`, `Group.multRelCommProb 0 H K` equals `(Nat.card K : ℚ)⁻¹`. -/
@[simp]
theorem multRelCommProb_zero (H K : Subgroup G) :
    multRelCommProb 0 H K = (Nat.card K : ℚ)⁻¹ := by
  have hnum : Nat.card {p : (Fin 0 → H) × K //
      iteratedElemCommutator 0 (fun i ↦ (p.1 i : G)) (p.2 : G) = 1} = 1 := by
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun p q ↦ ?_⟩, ⟨⟨(Fin.elim0, 1), rfl⟩⟩⟩
    exact Subtype.ext (Prod.ext (Subsingleton.elim _ _) (Subtype.ext
        (p.property.trans q.property.symm)))
  rw [multRelCommProb_def, hnum, Nat.cast_one, pow_zero, one_mul, one_div]

/-- At `n = 1`, `Group.multRelCommProb 1 H K` coincides with `Group.relCommProb H K`. -/
@[simp]
theorem multRelCommProb_one_eq_relCommProb (H K : Subgroup G) :
    multRelCommProb 1 H K = relCommProb H K := by
  have hnum : Nat.card {p : (Fin 1 → H) × K //
      iteratedElemCommutator 1 (fun i ↦ (p.1 i : G)) (p.2 : G) = 1} =
      Nat.card {p : H × K // Commute (p.1 : G) (p.2 : G)} :=
    Nat.card_congr
      { toFun := fun p ↦ ⟨(p.val.1 0, p.val.2), by
          have hp := p.property
          rwa [iteratedElemCommutator_one, commutatorElement_eq_one_iff_commute] at hp⟩
        invFun := fun q ↦ ⟨(fun _ ↦ q.val.1, q.val.2), by
          rw [iteratedElemCommutator_one, commutatorElement_eq_one_iff_commute]
          exact q.property⟩
        left_inv := fun p ↦
          Subtype.ext (Prod.ext (funext fun i ↦ by rw [Fin.eq_zero i]) rfl)
        right_inv := fun _ ↦ rfl }
  rw [multRelCommProb_def, relCommProb_def, hnum, pow_one]

/-- Multiple relative commutativity degree equals `1` in a finite group iff the constant-left
iterated subgroup commutator `Subgroup.iteratedCommutator n (fun _ ↦ H) K` vanishes. -/
theorem multRelCommProb_eq_one_iff [Finite G] (n : ℕ) (H K : Subgroup G) :
    multRelCommProb n H K = 1 ↔ Subgroup.iteratedCommutator n (fun _ ↦ H) K = ⊥ := by
  have hden : (Nat.card H : ℚ) ^ n * (Nat.card K : ℚ) ≠ 0 :=
    (mul_pos (pow_pos (Nat.cast_pos.mpr Nat.card_pos) n) (Nat.cast_pos.mpr Nat.card_pos)).ne'
  have hcard : Nat.card ((Fin n → H) × K) = Nat.card H ^ n * Nat.card K := by
    rw [Nat.card_prod, Nat.card_fun, Nat.card_fin]
  rw [multRelCommProb_def, div_eq_one_iff_eq hden, ← Nat.cast_pow, ← Nat.cast_mul, ← hcard,
    Nat.cast_inj, natCard_subtype_eq_iff, Subgroup.iteratedCommutator_const_eq_bot_iff]
  exact ⟨fun h f k ↦ h (f, k), fun h ⟨f, k⟩ ↦ h f k⟩

/-- Multiple relative commutativity degree with `⊥` on the right equals `1` in a finite group. -/
@[simp]
theorem multRelCommProb_bot_right [Finite G] (n : ℕ) (H : Subgroup G) :
    multRelCommProb n H ⊥ = 1 :=
  (multRelCommProb_eq_one_iff n H ⊥).mpr (Subgroup.iteratedCommutator_bot_right n _)

/-- Lower bound `(Nat.card H : ℚ) ^ n ≤ (Nat.card H : ℚ) ^ (n + 1) * multRelCommProb n H H`,
valid for all `n : ℕ` (in particular for `1 ≤ n`) in a finite group. -/
theorem card_pow_le_card_pow_succ_mul_multRelCommProb [Finite G] (n : ℕ) (H : Subgroup G) :
    (Nat.card H : ℚ) ^ n ≤ (Nat.card H : ℚ) ^ (n + 1) * multRelCommProb n H H := by
  have hden : (Nat.card H : ℚ) ^ n * (Nat.card H : ℚ) ≠ 0 :=
    (mul_pos (pow_pos (Nat.cast_pos.mpr Nat.card_pos) n) (Nat.cast_pos.mpr Nat.card_pos)).ne'
  have hinj : Function.Injective (fun f : Fin n → H ↦
      (⟨(f, (1 : H)), iteratedElemCommutator_one_right _ _⟩ :
        {p : (Fin n → H) × H //
          iteratedElemCommutator n (fun i ↦ (p.1 i : G)) (p.2 : G) = 1})) :=
    fun _ _ h ↦ congrArg (fun p ↦ p.val.1) h
  have hle : Nat.card (Fin n → H) ≤ Nat.card {p : (Fin n → H) × H //
      iteratedElemCommutator n (fun i ↦ (p.1 i : G)) (p.2 : G) = 1} :=
    Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_fun, Nat.card_fin] at hle
  rw [multRelCommProb_def, pow_succ, mul_div_cancel₀ _ hden]
  exact_mod_cast hle

/-- Group isomorphisms preserve `Group.multRelCommProb` via `Subgroup.map`. -/
theorem multRelCommProb_congr {G' : Type*} [Group G']
    (e : G ≃* G') (n : ℕ) (H K : Subgroup G) :
    multRelCommProb n (H.map (e : G →* G')) (K.map (e : G →* G')) = multRelCommProb n H K := by
  let eH := e.subgroupMap H
  let eK := e.subgroupMap K
  have hnum : Nat.card {q : (Fin n → H.map (e : G →* G')) × K.map (e : G →* G') //
        iteratedElemCommutator n (fun i ↦ (q.1 i : G')) (q.2 : G') = 1} =
      Nat.card {p : (Fin n → H) × K //
        iteratedElemCommutator n (fun i ↦ (p.1 i : G)) (p.2 : G) = 1} := by
    refine Nat.card_congr
      { toFun := fun q ↦ ⟨(fun i ↦ eH.symm (q.val.1 i), eK.symm q.val.2), ?_⟩
        invFun := fun p ↦ ⟨(fun i ↦ eH (p.val.1 i), eK p.val.2), ?_⟩
        left_inv := fun q ↦
          Subtype.ext (Prod.ext (funext fun i ↦ eH.apply_symm_apply _) (eK.apply_symm_apply _))
        right_inv := fun p ↦
          Subtype.ext (Prod.ext (funext fun i ↦ eH.symm_apply_apply _) (eK.symm_apply_apply _)) }
    · have hmap := congrArg (e.symm : G' →* G) q.property
      rw [MonoidHom.map_iteratedElemCommutator, map_one] at hmap
      simpa [eH, eK, MulEquiv.subgroupMap_symm_apply] using hmap
    · have hmap := congrArg (e : G →* G') p.property
      rw [MonoidHom.map_iteratedElemCommutator, map_one] at hmap
      simpa [eH, eK] using hmap
  rw [multRelCommProb_def, multRelCommProb_def, hnum, Nat.card_congr eH.symm.toEquiv,
    Nat.card_congr eK.symm.toEquiv]

end RelativeProbability

end Group

/-! ### Explicit finite-group witnesses -/

namespace Multiplicative

/-- Positive abelian witness: every pair of subgroups of `Multiplicative (ZMod 2)` has relative
commutativity degree `1`. -/
@[simp]
theorem relCommProb_zmod_two {H K : Subgroup (Multiplicative (ZMod 2))} :
    Group.relCommProb H K = 1 :=
  Group.relCommProb_eq_one H K

end Multiplicative

namespace DihedralGroup

/-- Non-abelian witness: `DihedralGroup 3` has `relCommProb ⊤ ⊤ = 1 / 2`. -/
@[simp]
theorem relCommProb_top_top_three :
    Group.relCommProb (⊤ : Subgroup (DihedralGroup 3)) (⊤ : Subgroup (DihedralGroup 3)) =
      1 / 2 := by
  rw [Group.relCommProb_top_top_eq_commProb, DihedralGroup.commProb_odd (by decide)]
  norm_num

end DihedralGroup
