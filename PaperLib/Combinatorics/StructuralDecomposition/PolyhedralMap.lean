module

public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralSkeleton
public import PaperLib.Combinatorics.RibbonGraph.Contraction

import Mathlib.GroupTheory.Perm.Cycle.Concrete

/-!
# Combinatorial Three-Polyhedral Maps and Exact Self-Duality

Develops combinatorial genus-$0$, simple, $3$-vertex-connected dart maps
(`SimpleGraph.PolyhedralMap`), proves the $1$- and $2$-transposition Euler-characteristic
separation lemmas, and establishes exact Poincaré self-duality (`SimpleGraph.PolyhedralMap.dual`).
-/

@[expose] public section

namespace SimpleGraph

section DartMapHelpers

open Equiv Equiv.Perm TauCeti

variable {D : Type}

/-- On a finite type, `σ.SameCycle x y` is equivalent to reaching `y` from `x` by a nonnegative
power of `σ`. -/
theorem sameCycle_iff_exists_nat_pow [Finite D] {σ : Perm D} {x y : D} :
    σ.SameCycle x y ↔ ∃ k : ℕ, (σ ^ k) x = y := by
  constructor
  · rintro ⟨z, rfl⟩
    have hfin : IsOfFinOrder σ := isOfFinOrder_of_finite σ
    have hord_pos : 0 < orderOf σ := orderOf_pos_iff.mpr hfin
    have hord_pos_int : (0 : ℤ) < orderOf σ := Int.natCast_pos.mpr hord_pos
    let k : ℕ := (z % (orderOf σ : ℤ)).toNat
    have hk_cast : (k : ℤ) = z % (orderOf σ : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg z (ne_of_gt hord_pos_int))
    refine ⟨k, ?_⟩
    rw [← zpow_natCast, hk_cast]
    have hdiv : z = (orderOf σ : ℤ) * (z / (orderOf σ : ℤ)) + z % (orderOf σ : ℤ) :=
      (Int.mul_ediv_add_emod z (orderOf σ : ℤ)).symm
    have hpow_ord : σ ^ (orderOf σ : ℤ) = 1 := by
      rw [zpow_natCast, pow_orderOf_eq_one]
    have hEq : σ ^ z = σ ^ (z % (orderOf σ : ℤ)) := by
      conv_lhs => rw [hdiv, zpow_add, zpow_mul, hpow_ord, one_zpow, one_mul]
    rw [hEq]
  · rintro ⟨k, rfl⟩
    exact ⟨k, by simp⟩

/-- The vertex type of a permutation `ρ` on a dart set `D`, given by its cycle quotient. -/
def dartVert (ρ : Perm D) : Type :=
  Quotient (Perm.SameCycle.setoid ρ)

/-- The canonical projection sending a dart to its vertex orbit. -/
def dartVertMk (ρ : Perm D) (d : D) : dartVert ρ :=
  Quotient.mk (Perm.SameCycle.setoid ρ) d

@[simp]
theorem dartVertMk_eq_iff {ρ : Perm D} {d e : D} :
    dartVertMk ρ d = dartVertMk ρ e ↔ ρ.SameCycle d e :=
  Quotient.eq (r := Perm.SameCycle.setoid ρ)

@[simp]
theorem dartVertMk_apply (ρ : Perm D) (d : D) :
    dartVertMk ρ (ρ d) = dartVertMk ρ d :=
  dartVertMk_eq_iff.mpr ⟨-1, by simp⟩

theorem dartVertMk_symm_apply (ρ : Perm D) (d : D) :
    dartVertMk ρ (ρ⁻¹ d) = dartVertMk ρ d :=
  dartVertMk_eq_iff.mpr ⟨1, by simp⟩

/-- The underlying simple graph of a dart pair `(ρ, α)`: vertices are `ρ`-orbits, and two distinct
vertices are adjacent if some dart connects them across `α`. -/
def dartGraph (ρ α : Perm D) : SimpleGraph (dartVert ρ) where
  Adj u v :=
    u ≠ v ∧ ∃ d : D,
      (dartVertMk ρ d = u ∧ dartVertMk ρ (α d) = v) ∨
        (dartVertMk ρ d = v ∧ dartVertMk ρ (α d) = u)
  symm := ⟨fun _ _ ⟨hne, d, hd⟩ ↦ ⟨hne.symm, d, hd.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- When `α` is an involution, adjacency in `dartGraph ρ α` simplifies to a single directed dart
condition. -/
theorem dartGraph_adj_iff {ρ α : Perm D} (hα : Function.Involutive α) {u v : dartVert ρ} :
    (dartGraph ρ α).Adj u v ↔
      u ≠ v ∧ ∃ d : D, dartVertMk ρ d = u ∧ dartVertMk ρ (α d) = v := by
  constructor
  · rintro ⟨hne, d, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨hne, d, h1, h2⟩
    · exact ⟨hne, α d, h2, by rwa [hα d]⟩
  · rintro ⟨hne, d, h1, h2⟩
    exact ⟨hne, d, Or.inl ⟨h1, h2⟩⟩

/-- Right-multiplying a permutation by a swap within a cycle increases `orbitCount` by `1`. -/
theorem orbitCount_mul_swap_of_sameCycle [Finite D] [DecidableEq D] {σ : Perm D} {a b : D}
    (hab : a ≠ b) (h : σ.SameCycle a b) :
    orbitCount (σ * Equiv.swap a b) = orbitCount σ + 1 := by
  have hconj : σ * Equiv.swap a b = σ * (Equiv.swap a b * σ) * σ⁻¹ := by group
  rw [hconj, orbitCount_conj]
  exact orbitCount_swap_mul_of_sameCycle hab h

/-- Right-multiplying a permutation by a swap between distinct cycles decreases `orbitCount`
by `1`. -/
theorem orbitCount_mul_swap_add_one_of_not_sameCycle [Finite D] [DecidableEq D]
    {σ : Perm D} {a b : D} (h : ¬ σ.SameCycle a b) :
    orbitCount (σ * Equiv.swap a b) + 1 = orbitCount σ := by
  have hconj : σ * Equiv.swap a b = σ * (Equiv.swap a b * σ) * σ⁻¹ := by group
  rw [hconj, orbitCount_conj]
  exact orbitCount_swap_mul_add_one_of_not_sameCycle h

/-- In `σ * swap a b` when `a` and `b` lie in distinct cycles of `σ`, every element of `a`'s cycle
and every element of `b`'s cycle lie in the same cycle of `σ * swap a b`. -/
theorem sameCycle_mul_swap_of_not_sameCycle [Finite D] [DecidableEq D] {σ : Perm D} {a b x y : D}
    (h : ¬ σ.SameCycle a b) (hxa : σ.SameCycle x a) (hyb : σ.SameCycle y b) :
    (σ * Equiv.swap a b).SameCycle x y := by
  classical
  let τ : Perm D := σ * Equiv.swap a b
  have hτ_ne : ∀ z : D, z ≠ a → z ≠ b → τ z = σ z := fun z hza hzb ↦ by
    simp [τ, Equiv.swap_apply_of_ne_of_ne hza hzb]
  have hreach_symm : ∀ (u v z : D), (u = a ∧ v = b ∨ u = b ∧ v = a) → ¬ σ.SameCycle u v →
      σ.SameCycle z u → ∃ k : ℕ, (τ ^ k) (σ u) = z := by
    intro u v z huv_eq huv hzu
    have hmem : ∃ n : ℕ, (σ ^ n) (σ u) = z := by
      have h1 : σ.SameCycle (σ u) u := ⟨-1, by simp⟩
      exact sameCycle_iff_exists_nat_pow.mp (h1.trans hzu.symm)
    let k := Nat.find hmem
    have hk : (σ ^ k) (σ u) = z := Nat.find_spec hmem
    have hpow : ∀ m ≤ k, (τ ^ m) (σ u) = (σ ^ m) (σ u) := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ih =>
        have hlt : m < k := hm
        have hprev := ih (Nat.le_of_lt hlt)
        rw [pow_succ', Perm.mul_apply, hprev, pow_succ', Perm.mul_apply]
        have hnev : (σ ^ m) (σ u) ≠ v := by
          intro hEq
          apply huv
          have h1 : σ.SameCycle u (σ u) := ⟨1, rfl⟩
          have h2 : σ.SameCycle (σ u) ((σ ^ m) (σ u)) := ⟨m, by simp⟩
          exact h1.trans (hEq ▸ h2)
        have hneu : (σ ^ m) (σ u) ≠ u := by
          intro hEq
          have hper : (σ ^ (m + 1)) u = u := by
            rw [pow_succ, Perm.mul_apply]; exact hEq
          have hsub : k - (m + 1) < k := Nat.sub_lt (Nat.zero_lt_of_lt hlt) (Nat.succ_pos m)
          have hspec : (σ ^ (k - (m + 1))) (σ u) = z := by
            have hadd : k - (m + 1) + (m + 1) = k := Nat.sub_add_cancel hm
            have hstep : (σ ^ (m + 1)) (σ u) = σ u := by
              rw [← Perm.mul_apply, ← pow_succ, pow_succ', Perm.mul_apply, hper]
            calc (σ ^ (k - (m + 1))) (σ u)
                = (σ ^ (k - (m + 1))) ((σ ^ (m + 1)) (σ u)) := by rw [hstep]
              _ = ((σ ^ (k - (m + 1))) * (σ ^ (m + 1))) (σ u) := rfl
              _ = (σ ^ (k - (m + 1) + (m + 1))) (σ u) := by rw [← pow_add]
              _ = (σ ^ k) (σ u) := by rw [hadd]
              _ = z := hk
          exact Nat.find_min hmem hsub hspec
        rcases huv_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hτ_ne _ hneu hnev
        · exact hτ_ne _ hnev hneu
    exact ⟨k, (hpow k le_rfl).trans hk⟩
  obtain ⟨kx, hkx⟩ := hreach_symm a b x (Or.inl ⟨rfl, rfl⟩) h hxa
  obtain ⟨ky, hky⟩ := hreach_symm b a y (Or.inr ⟨rfl, rfl⟩) (fun hba ↦ h hba.symm) hyb
  obtain ⟨kb, hkb⟩ :=
    hreach_symm b a b (Or.inr ⟨rfl, rfl⟩) (fun hba ↦ h hba.symm) Perm.SameCycle.rfl
  have hbx : τ.SameCycle b x := by
    have h1 : τ.SameCycle b (σ a) := ⟨1, by simp [τ]⟩
    have h2 : τ.SameCycle (σ a) x := ⟨kx, by simpa using hkx⟩
    exact h1.trans h2
  have hay : τ.SameCycle a y := by
    have h1 : τ.SameCycle a (σ b) := ⟨1, by simp [τ]⟩
    have h2 : τ.SameCycle (σ b) y := ⟨ky, by simpa using hky⟩
    exact h1.trans h2
  have hab_sc : τ.SameCycle a b := by
    have h1 : τ.SameCycle a (σ b) := ⟨1, by simp [τ]⟩
    have h2 : τ.SameCycle (σ b) b := ⟨kb, by simpa using hkb⟩
    exact h1.trans h2
  exact hbx.symm.trans (hab_sc.symm.trans hay)

/-- Left-multiplying `σ` by `swap a b` when `a` and `b` lie in distinct `σ`-cycles merges their
cycles. -/
theorem sameCycle_swap_mul_of_not_sameCycle [Finite D] [DecidableEq D] {σ : Perm D} {a b x y : D}
    (h : ¬ σ.SameCycle a b) (hxa : σ.SameCycle x a) (hyb : σ.SameCycle y b) :
    (Equiv.swap a b * σ).SameCycle x y := by
  have heq : Equiv.swap a b * σ = σ * Equiv.swap (σ⁻¹ a) (σ⁻¹ b) := by
    ext z
    simp only [Perm.mul_apply]
    by_cases h1 : z = σ⁻¹ a
    · subst h1; simp
    · by_cases h2 : z = σ⁻¹ b
      · subst h2; simp
      · have h1' : σ z ≠ a := fun hEq ↦ h1 (by simp [← hEq])
        have h2' : σ z ≠ b := fun hEq ↦ h2 (by simp [← hEq])
        rw [Equiv.swap_apply_of_ne_of_ne h1' h2', Equiv.swap_apply_of_ne_of_ne h1 h2]
  rw [heq]
  have h' : ¬ σ.SameCycle (σ⁻¹ a) (σ⁻¹ b) := fun hsc ↦ by
    have ha : σ.SameCycle a (σ⁻¹ a) := ⟨-1, by simp⟩
    have hb : σ.SameCycle (σ⁻¹ b) b := ⟨1, by simp⟩
    exact h (ha.trans (hsc.trans hb))
  have ha' : σ.SameCycle a (σ⁻¹ a) := ⟨-1, by simp⟩
  have hb' : σ.SameCycle b (σ⁻¹ b) := ⟨-1, by simp⟩
  exact sameCycle_mul_swap_of_not_sameCycle h' (hxa.trans ha') (hyb.trans hb')

/-- A swap on `{a, b}` leaves every `σ`-cycle disjoint from `{a, b}` unchanged. -/
theorem sameCycle_mul_swap_of_not_sameCycle_both [Finite D] [DecidableEq D]
    {σ : Perm D} {a b x y : D}
    (hxa : ¬ σ.SameCycle x a) (hxb : ¬ σ.SameCycle x b) (hxy : σ.SameCycle x y) :
    (σ * Equiv.swap a b).SameCycle x y := by
  rw [sameCycle_iff_exists_nat_pow] at hxy ⊢
  obtain ⟨k, rfl⟩ := hxy
  refine ⟨k, ?_⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply, Perm.mul_apply]
    have hnea : (σ ^ k) x ≠ a := fun hEq ↦ hxa (hEq ▸ ⟨k, by simp⟩)
    have hneb : (σ ^ k) x ≠ b := fun hEq ↦ hxb (hEq ▸ ⟨k, by simp⟩)
    rw [Equiv.swap_apply_of_ne_of_ne hnea hneb]

/-- If `ρ'` preserves every `ρ`-cycle outside `S`, and `(dartGraph ρ α).induce Sᶜ` is preconnected,
then all darts whose `ρ`-vertex lies outside `S` belong to a single orbit of `⟨ρ', α⟩`. -/
theorem sameOrbit_closure_of_induce_preconnected [Finite D] {ρ ρ' α : Perm D}
    (hα : Function.Involutive α) {S : Set (dartVert ρ)}
    (hpre : ((dartGraph ρ α).induce Sᶜ).Preconnected)
    (hrot : ∀ d : D, dartVertMk ρ d ∉ S → ρ' d = ρ d)
    {d₁ d₂ : D} (hd₁ : dartVertMk ρ d₁ ∉ S) (hd₂ : dartVertMk ρ d₂ ∉ S) :
    MulAction.orbitRel (Subgroup.closure ({ρ', α} : Set (Perm D))) D d₁ d₂ := by
  let G : Subgroup (Perm D) := Subgroup.closure ({ρ', α} : Set (Perm D))
  have hρ'_mem : ρ' ∈ G := Subgroup.subset_closure (by simp)
  have hα_mem : α ∈ G := Subgroup.subset_closure (by simp)
  have hsame_v : ∀ {x y : D}, dartVertMk ρ x ∉ S → ρ.SameCycle x y →
      MulAction.orbitRel G D x y := by
    intro x y hx hxy
    rw [sameCycle_iff_exists_nat_pow] at hxy
    obtain ⟨k, rfl⟩ := hxy
    have hpow : (ρ' ^ k) x = (ρ ^ k) x := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
        apply hrot
        have heq : dartVertMk ρ ((ρ ^ k) x) = dartVertMk ρ x :=
          dartVertMk_eq_iff.mpr (Perm.SameCycle.symm ⟨k, by simp⟩)
        rwa [heq]
    exact ⟨⟨(ρ' ^ k)⁻¹, inv_mem (pow_mem hρ'_mem k)⟩, by
      change ((ρ' ^ k)⁻¹ : Perm D) ((ρ ^ k) x) = x
      rw [← hpow, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]⟩
  obtain ⟨w⟩ := hpre ⟨dartVertMk ρ d₁, hd₁⟩ ⟨dartVertMk ρ d₂, hd₂⟩
  have hwalk : ∀ {u v : {x : dartVert ρ // x ∈ Sᶜ}},
      ((dartGraph ρ α).induce Sᶜ).Walk u v →
        ∀ {x y : D}, dartVertMk ρ x = u.val → dartVertMk ρ y = v.val →
          MulAction.orbitRel G D x y := by
    intro u v p
    induction p with
    | @nil u =>
      intro x y hx hy
      exact hsame_v (hx.symm ▸ u.property) (dartVertMk_eq_iff.mp (hx.trans hy.symm))
    | @cons u v w hadj q ih =>
      intro x y hx hy
      obtain ⟨_, d, hdu, hdv⟩ := (dartGraph_adj_iff hα).mp hadj
      have h1 : MulAction.orbitRel G D x d :=
        hsame_v (hx.symm ▸ u.property) (dartVertMk_eq_iff.mp (hx.trans hdu.symm))
      have h2 : MulAction.orbitRel G D d (α d) :=
        ⟨⟨α, hα_mem⟩, by change α (α d) = d; exact hα d⟩
      have h3 : MulAction.orbitRel G D (α d) y := ih hdv hy
      exact (MulAction.orbitRel G D).iseqv.trans ((MulAction.orbitRel G D).iseqv.trans h1 h2) h3
  exact hwalk w rfl rfl

/-- If deleting a set `F` of edges from `dartGraph ρ α` leaves it preconnected, and `α'` agrees
with `α` on all darts whose edge is not in `F`, then `⟨ρ, α'⟩` acts pretransitively on `D`. -/
theorem isPretransitive_of_deleteEdges_preconnected {ρ α α' : Perm D}
    (hα : Function.Involutive α) (hα' : Function.Involutive α')
    {F : Set (Sym2 (dartVert ρ))}
    (hpre : ((dartGraph ρ α).deleteEdges F).Preconnected)
    (hagree : ∀ d : D, s(dartVertMk ρ d, dartVertMk ρ (α d)) ∉ F → α' d = α d) :
    MulAction.IsPretransitive (Subgroup.closure ({ρ, α'} : Set (Perm D))) D := by
  let G : Subgroup (Perm D) := Subgroup.closure ({ρ, α'} : Set (Perm D))
  have hρ_mem : ρ ∈ G := Subgroup.subset_closure (by simp)
  have hα'_mem : α' ∈ G := Subgroup.subset_closure (by simp)
  have hsame_v : ∀ {x y : D}, ρ.SameCycle x y → MulAction.orbitRel G D x y := by
    intro x y hxy
    rcases hxy with ⟨k, rfl⟩
    exact ⟨⟨(ρ ^ k)⁻¹, inv_mem (zpow_mem hρ_mem k)⟩, by
      change ((ρ ^ k)⁻¹ : Perm D) ((ρ ^ k) x) = x
      rw [← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]⟩
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨w⟩ := hpre (dartVertMk ρ x) (dartVertMk ρ y)
  have hwalk : ∀ {u v : dartVert ρ}, ((dartGraph ρ α).deleteEdges F).Walk u v →
      ∀ {a b : D}, dartVertMk ρ a = u → dartVertMk ρ b = v →
        MulAction.orbitRel G D a b := by
    intro u v p
    induction p with
    | nil =>
      intro a b ha hb
      exact hsame_v (dartVertMk_eq_iff.mp (ha.trans hb.symm))
    | @cons u v w hadj q ih =>
      intro a b ha hb
      rw [deleteEdges_adj] at hadj
      obtain ⟨⟨_, d, hdu, hdv⟩, hnotF⟩ := (dartGraph_adj_iff hα).mp hadj.1, hadj.2
      have hdα' : α' d = α d := hagree d (by rwa [hdu, hdv])
      have h1 : MulAction.orbitRel G D a d := hsame_v (dartVertMk_eq_iff.mp (ha.trans hdu.symm))
      have h2 : MulAction.orbitRel G D d (α d) :=
        ⟨⟨α', hα'_mem⟩, by change α' (α d) = d; rw [← hdα', hα' d]⟩
      have h3 : MulAction.orbitRel G D (α d) b := ih hdv hb
      exact (MulAction.orbitRel G D).iseqv.trans ((MulAction.orbitRel G D).iseqv.trans h1 h2) h3
  have horb := hwalk w rfl rfl
  rcases horb with ⟨g, hg⟩
  exact ⟨g⁻¹, by
    change (g⁻¹ : G) • x = y
    rw [← hg, inv_smul_smul]⟩

/-- If `dartEulerChar ρ α > 2` on a finite nonempty type, then `⟨ρ, α⟩` cannot act
pretransitively. -/
theorem not_isPretransitive_of_two_lt_dartEulerChar [Fintype D] [Nonempty D] {ρ α : Perm D}
    (h : 2 < dartEulerChar ρ α) :
    ¬ MulAction.IsPretransitive (Subgroup.closure ({ρ, α} : Set (Perm D))) D := fun hpre ↦ by
  have hle := dartEulerChar_le_two_of_isPretransitive hpre
  omega

end DartMapHelpers

/-! ### 2. Combinatorial Polyhedral Maps (`PolyhedralMap`) -/

section PolyhedralMapCore

open Equiv Equiv.Perm TauCeti

/-- A combinatorial $3$-polyhedral map on a finite dart type `D`: a genus-$0$ connected dart
map `(rot, inv)` whose underlying graph is simple (no loops, no parallel edges) and
$3$-vertex-connected. -/
structure PolyhedralMap (D : Type) [Fintype D] where
  /-- Cyclic vertex rotation permutation on darts. -/
  rot : Perm D
  /-- Fixed-point-free edge involution pairing opposite half-edges. -/
  inv : Perm D
  /-- `inv` is an involution. -/
  inv_involutive : Function.Involutive inv
  /-- `inv` has no fixed points. -/
  inv_ne_self : ∀ d : D, inv d ≠ d
  /-- The monodromy group `⟨rot, inv⟩` acts transitively on darts. -/
  pretransitive : MulAction.IsPretransitive (Subgroup.closure ({rot, inv} : Set (Perm D))) D
  /-- The map has genus $0$ (Euler characteristic $2$). -/
  eulerChar_eq_two : dartEulerChar rot inv = 2
  /-- No edge is a self-loop. -/
  no_loops : ∀ d : D, ¬ rot.SameCycle d (inv d)
  /-- No two distinct darts connect the same ordered pair of vertices (simple graph). -/
  no_parallel : ∀ d e : D, rot.SameCycle d e → rot.SameCycle (inv d) (inv e) → d = e
  /-- The underlying vertex graph is $3$-vertex-connected. -/
  vertexConnected_three : (dartGraph rot inv).IsVertexConnected 3

namespace PolyhedralMap

variable {D : Type} [Fintype D] (M : PolyhedralMap D)

/-- The face rotation permutation `inv * rot`. -/
def faceRot : Perm D := M.inv * M.rot

/-- Definitional characterization of `faceRot`. -/
theorem faceRot_def : M.faceRot = M.inv * M.rot := rfl

/-- The vertex type of `M` (orbits of `M.rot`). -/
abbrev Vert : Type := dartVert M.rot

/-- The face type of `M` (orbits of `M.faceRot`). -/
abbrev Face : Type := dartVert M.faceRot

/-- The vertex incident to dart `d`. -/
def vertOf (d : D) : M.Vert := dartVertMk M.rot d

/-- The face incident to dart `d`. -/
def faceOf (d : D) : M.Face := dartVertMk M.faceRot d

/-- The underlying $1$-skeleton simple graph of `M`. -/
def graph : SimpleGraph M.Vert := dartGraph M.rot M.inv

/-- The underlying dual simple graph of `M` on faces. -/
def dualGraph : SimpleGraph M.Face := dartGraph M.faceRot M.inv

/-- Vertex-face incidence: `v` and `f` are incident if some dart belongs to both. -/
def Incident (v : M.Vert) (f : M.Face) : Prop :=
  ∃ d : D, M.vertOf d = v ∧ M.faceOf d = f

@[simp]
theorem inv_inv (d : D) : M.inv (M.inv d) = d := M.inv_involutive d

@[simp]
theorem inv_mul_inv : M.inv * M.inv = 1 := Equiv.ext M.inv_involutive

@[simp]
theorem vertOf_eq_iff {d e : D} : M.vertOf d = M.vertOf e ↔ M.rot.SameCycle d e :=
  dartVertMk_eq_iff

@[simp]
theorem faceOf_eq_iff {d e : D} : M.faceOf d = M.faceOf e ↔ M.faceRot.SameCycle d e :=
  dartVertMk_eq_iff

@[simp]
theorem vertOf_rot (d : D) : M.vertOf (M.rot d) = M.vertOf d :=
  dartVertMk_apply M.rot d

theorem vertOf_rot_inv (d : D) : M.vertOf (M.rot⁻¹ d) = M.vertOf d :=
  dartVertMk_symm_apply M.rot d

@[simp]
theorem faceOf_faceRot (d : D) : M.faceOf (M.faceRot d) = M.faceOf d :=
  dartVertMk_apply M.faceRot d

theorem faceOf_faceRot_inv (d : D) : M.faceOf (M.faceRot⁻¹ d) = M.faceOf d :=
  dartVertMk_symm_apply M.faceRot d

theorem vertOf_inv_ne (d : D) : M.vertOf (M.inv d) ≠ M.vertOf d := fun h ↦
  M.no_loops d (M.vertOf_eq_iff.mp h).symm

theorem graph_adj_iff {u v : M.Vert} :
    M.graph.Adj u v ↔ u ≠ v ∧ ∃ d : D, M.vertOf d = u ∧ M.vertOf (M.inv d) = v :=
  dartGraph_adj_iff M.inv_involutive

theorem graph_adj_of_dart (d : D) : M.graph.Adj (M.vertOf d) (M.vertOf (M.inv d)) :=
  M.graph_adj_iff.mpr ⟨(M.vertOf_inv_ne d).symm, d, rfl, rfl⟩

/-- Every polyhedral map has at least $4$ vertices. -/
theorem four_le_natCard_vert : 4 ≤ Nat.card M.Vert := by
  have hfin : Finite M.Vert := Quotient.finite _
  exact M.vertexConnected_three.add_one_le_natCard

/-- Every polyhedral map has a nonempty dart set. -/
theorem nonempty_dart (M : PolyhedralMap D) : Nonempty D := by
  have h4 := M.four_le_natCard_vert
  have hne : Nonempty M.Vert := (Nat.card_pos_iff.mp (by omega)).1
  obtain ⟨v⟩ := hne
  exact Quotient.inductionOn v fun d ↦ ⟨d⟩

/-- The number of darts at vertex `v` (its degree). -/
noncomputable def degree (v : M.Vert) : ℕ :=
  ({d : D | M.vertOf d = v} : Set D).ncard

/-- Definitional characterization of `degree`. -/
theorem degree_def (v : M.Vert) : M.degree v = ({d : D | M.vertOf d = v} : Set D).ncard := rfl

/-- The number of darts in face `f` (its boundary length). -/
noncomputable def faceSize (f : M.Face) : ℕ :=
  ({d : D | M.faceOf d = f} : Set D).ncard

/-- Definitional characterization of `faceSize`. -/
theorem faceSize_def (f : M.Face) : M.faceSize f = ({d : D | M.faceOf d = f} : Set D).ncard := rfl

/-- Every edge of `M.graph` is realized by a unique directed dart from `u` to `v`. -/
theorem exists_unique_dart_of_adj {u v : M.Vert} (h : M.graph.Adj u v) :
    ∃! d : D, M.vertOf d = u ∧ M.vertOf (M.inv d) = v := by
  obtain ⟨_, d, hdu, hdv⟩ := M.graph_adj_iff.mp h
  refine ⟨d, ⟨hdu, hdv⟩, fun e ⟨heu, hev⟩ ↦ ?_⟩
  exact M.no_parallel e d (M.vertOf_eq_iff.mp (heu.trans hdu.symm))
    (M.vertOf_eq_iff.mp (hev.trans hdv.symm))

/-- Every vertex in a polyhedral map has degree at least $3$. -/
theorem three_le_degree (v : M.Vert) : 3 ≤ M.degree v := by
  classical
  have hfin : Finite M.Vert := Quotient.finite _
  let : Fintype M.Vert := Fintype.ofFinite M.Vert
  have hnt : Nontrivial M.Vert := by
    have h4 := M.four_le_natCard_vert
    rw [Nat.card_eq_fintype_card] at h4
    exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hedge : M.graph.IsEdgeConnected 3 := M.vertexConnected_three.isEdgeConnected
  have hdeg : 3 ≤ M.graph.degree v := by
    have h := hedge.le_degree (u := v)
    exact_mod_cast h
  have hcard : M.graph.degree v ≤ M.degree v := by
    rw [SimpleGraph.degree, degree]
    let S : Set D := {d : D | M.vertOf d = v}
    let f : D → M.Vert := fun d ↦ M.vertOf (M.inv d)
    have hsub : (M.graph.neighborFinset v : Set M.Vert) ⊆ f '' S := by
      intro w hw
      rw [Finset.mem_coe, mem_neighborFinset] at hw
      obtain ⟨_, d, hdv, hdw⟩ := M.graph_adj_iff.mp hw
      exact ⟨d, hdv, hdw⟩
    have hle := Set.ncard_le_ncard hsub ((Set.toFinite S).image f)
    rw [Set.ncard_coe_finset] at hle
    exact hle.trans (Set.ncard_image_le (Set.toFinite S))
  omega

/-- No dart is fixed by `M.rot`. -/
theorem rot_ne_self (d : D) : M.rot d ≠ d := by
  intro hfix
  have h3 := M.three_le_degree (M.vertOf d)
  have hsub : ({e : D | M.vertOf e = M.vertOf d} : Set D) ⊆ {d} := by
    intro e he
    rw [Set.mem_singleton_iff]
    have hsc : M.rot.SameCycle d e := (M.vertOf_eq_iff.mp he).symm
    rcases hsc with ⟨k, rfl⟩
    exact Perm.zpow_apply_eq_self_of_apply_eq_self hfix k
  have hle : M.degree (M.vertOf d) ≤ 1 := by
    have := Set.ncard_le_ncard hsub (Set.finite_singleton d)
    rwa [Set.ncard_singleton] at this
  omega

/-- Every face of `M` has boundary length at least $3$. -/
theorem three_le_faceSize (f : M.Face) : 3 ≤ M.faceSize f := by
  classical
  obtain ⟨d, rfl⟩ := Quotient.exists_rep f
  have h1 : M.faceRot d ≠ d := by
    intro hEq
    have : M.rot d = M.inv d := by
      have := congrArg M.inv hEq
      simpa [faceRot] using this
    exact M.no_loops d (this ▸ ⟨1, rfl⟩)
  have h2 : M.faceRot (M.faceRot d) ≠ d := by
    intro hEq
    set e := M.faceRot d
    have he1 : M.rot d = M.inv e := by
      have hinv : M.inv (M.inv (M.rot d)) = M.inv e := congrArg M.inv rfl
      simpa using hinv
    have he2 : M.rot e = M.inv d := by
      have := congrArg M.inv hEq
      simpa [faceRot, e] using this
    have hsc1 : M.rot.SameCycle d (M.inv e) := he1 ▸ ⟨1, rfl⟩
    have hsc2' : M.rot.SameCycle e (M.rot e) := ⟨1, rfl⟩
    have hsc2 : M.rot.SameCycle (M.inv d) e := he2 ▸ hsc2'.symm
    have heq_d : d = M.inv e :=
      M.no_parallel d (M.inv e) hsc1 (by simpa [M.inv_inv] using hsc2)
    exact M.rot_ne_self d (he1.trans heq_d.symm)
  have h3 : M.faceRot (M.faceRot d) ≠ M.faceRot d := fun hEq ↦ h1 (M.faceRot.injective hEq)
  let T : Finset D := {d, M.faceRot d, M.faceRot (M.faceRot d)}
  have hTcard : T.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h3.symm]
    · simp [h1.symm, h2.symm]
  have hTsub : (T : Set D) ⊆ {e : D | M.faceOf e = M.faceOf d} := by
    intro e he
    simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl
    · rfl
    · exact M.faceOf_faceRot d
    · simp only [Set.mem_ofPred_eq, M.faceOf_faceRot]
  have hle := Set.ncard_le_ncard hTsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, hTcard] at hle
  exact hle

/-- Both sides of every edge lie in distinct faces (no bridges in `M`, no loops in `M.dual`). -/
theorem dual_no_loops (d : D) : ¬ M.faceRot.SameCycle d (M.inv d) := by
  classical
  intro hsc
  have : Nonempty D := M.nonempty_dart
  let α₁ : Perm D := deleteInvolution M.inv d
  have hχ : dartEulerChar M.rot α₁ = 4 := by
    have := dartEulerChar_delete_of_sameCycle_face (ρ := M.rot) (α := M.inv)
      (M.inv_ne_self d) hsc
    rw [M.eulerChar_eq_two] at this
    exact this
  have hedge : M.graph.IsEdgeConnected 3 := M.vertexConnected_three.isEdgeConnected
  let e : Sym2 M.Vert := s(M.vertOf d, M.vertOf (M.inv d))
  have hpre_del : (M.graph.deleteEdges {e}).Preconnected := by
    apply isEdgeConnected_iff.mp hedge
    rw [Set.encard_singleton]
    exact by decide
  have hpre_grp : MulAction.IsPretransitive (Subgroup.closure ({M.rot, α₁} : Set (Perm D))) D := by
    refine isPretransitive_of_deleteEdges_preconnected M.inv_involutive
      (involutive_deleteInvolution M.inv_involutive d) hpre_del fun z hz ↦ ?_
    refine deleteInvolution_apply_of_ne M.inv_involutive ?_ ?_
    · intro hEq; subst hEq; exact hz rfl
    · intro hEq; subst hEq; exact hz (by simp [e, vertOf, Sym2.eq_swap])
  exact not_isPretransitive_of_two_lt_dartEulerChar (by omega : 2 < dartEulerChar M.rot α₁) hpre_grp

/-- Distinct edges never separate the same ordered pair of faces (no $2$-edge cuts in `M`,
no parallel edges in `M.dual`). -/
theorem dual_no_parallel (d e : D)
    (h1 : M.faceRot.SameCycle d e) (h2 : M.faceRot.SameCycle (M.inv d) (M.inv e)) : d = e := by
  classical
  by_contra hne
  have : Nonempty D := M.nonempty_dart
  have hne_inv : e ≠ M.inv d := fun hEq ↦ M.dual_no_loops d (hEq ▸ h1)
  let α₁ : Perm D := deleteInvolution M.inv d
  let α₂ : Perm D := deleteInvolution α₁ e
  have hα₁_inv : Function.Involutive α₁ := involutive_deleteInvolution M.inv_involutive d
  have hα₂_inv : Function.Involutive α₂ := involutive_deleteInvolution hα₁_inv e
  have hα₁_e : α₁ e = M.inv e :=
    deleteInvolution_apply_of_ne M.inv_involutive (Ne.symm hne) hne_inv
  have hα₁_ne : α₁ e ≠ e := hα₁_e ▸ M.inv_ne_self e
  have hχ₁ : dartEulerChar M.rot α₁ = 2 := by
    have := dartEulerChar_delete_of_not_sameCycle_face (ρ := M.rot) (α := M.inv) (M.dual_no_loops d)
    rwa [M.eulerChar_eq_two] at this
  have hsc_merged : (α₁ * M.rot).SameCycle e (α₁ e) := by
    rw [hα₁_e]
    have hmul : α₁ * M.rot = Equiv.swap d (M.inv d) * M.faceRot := by
      simp [α₁, deleteInvolution_def, faceRot, mul_assoc]
    rw [hmul]
    exact sameCycle_swap_mul_of_not_sameCycle (M.dual_no_loops d) h1.symm h2.symm
  have hχ₂ : dartEulerChar M.rot α₂ = 4 := by
    have := dartEulerChar_delete_of_sameCycle_face (ρ := M.rot) (α := α₁) hα₁_ne hsc_merged
    rw [hχ₁] at this
    exact this
  have hedge : M.graph.IsEdgeConnected 3 := M.vertexConnected_three.isEdgeConnected
  let F : Set (Sym2 M.Vert) :=
    {s(M.vertOf d, M.vertOf (M.inv d)), s(M.vertOf e, M.vertOf (M.inv e))}
  have hpre_del : (M.graph.deleteEdges F).Preconnected := by
    apply isEdgeConnected_iff.mp hedge
    have hle : F.encard ≤ 2 := by
      calc F.encard ≤ ({s(M.vertOf e, M.vertOf (M.inv e))} : Set (Sym2 M.Vert)).encard + 1 :=
            Set.encard_insert_le _ _
        _ = 2 := by rw [Set.encard_singleton]; rfl
    exact lt_of_le_of_lt hle (by decide)
  have hpre_grp : MulAction.IsPretransitive (Subgroup.closure ({M.rot, α₂} : Set (Perm D))) D := by
    refine isPretransitive_of_deleteEdges_preconnected M.inv_involutive hα₂_inv hpre_del
      fun z hz ↦ ?_
    have hz_d : z ≠ d := fun hEq ↦ hz (by subst hEq; simp [F, vertOf])
    have hz_id : z ≠ M.inv d := fun hEq ↦ hz (by subst hEq; simp [F, vertOf, Sym2.eq_swap])
    have hz_e : z ≠ e := fun hEq ↦ hz (by subst hEq; simp [F, vertOf])
    have hz_ie : z ≠ α₁ e := by
      rw [hα₁_e]; intro hEq; exact hz (by subst hEq; simp [F, vertOf, Sym2.eq_swap])
    rw [deleteInvolution_apply_of_ne hα₁_inv hz_e hz_ie,
      deleteInvolution_apply_of_ne M.inv_involutive hz_d hz_id]
  exact not_isPretransitive_of_two_lt_dartEulerChar (by omega : 2 < dartEulerChar M.rot α₂) hpre_grp

/-! ### 3. Transposition Separation Lemmas and Exact Self-Duality -/

/-- **1-Transposition Lemma (Simple Faces)**: in a polyhedral map, no two distinct darts share both
their vertex and their face. -/
theorem same_vert_same_face_eq {d₁ d₂ : D}
    (hv : M.vertOf d₁ = M.vertOf d₂) (hf : M.faceOf d₁ = M.faceOf d₂) : d₁ = d₂ := by
  classical
  by_contra hne
  have : Nonempty D := M.nonempty_dart
  let ρ' : Perm D := M.rot * Equiv.swap d₁ d₂
  have hrot_cnt : orbitCount ρ' = orbitCount M.rot + 1 :=
    orbitCount_mul_swap_of_sameCycle hne (M.vertOf_eq_iff.mp hv)
  have hface_cnt : orbitCount (M.inv * ρ') = orbitCount M.faceRot + 1 := by
    have : M.inv * ρ' = M.faceRot * Equiv.swap d₁ d₂ := by simp [ρ', faceRot, mul_assoc]
    rw [this]
    exact orbitCount_mul_swap_of_sameCycle hne (M.faceOf_eq_iff.mp hf)
  have hχ : dartEulerChar ρ' M.inv = 4 := by
    have h2 := M.eulerChar_eq_two
    rw [dartEulerChar_def] at h2 ⊢
    change (orbitCount ρ' : ℤ) - involutionEdgeCount M.inv + orbitCount (M.inv * ρ') = 4
    change (orbitCount M.rot : ℤ) - involutionEdgeCount M.inv + orbitCount M.faceRot = 2 at h2
    omega
  let v : M.Vert := M.vertOf d₁
  have hpre_v : (M.graph.induce ({v} : Set M.Vert)ᶜ).Preconnected := by
    apply (isVertexConnected_iff.mp M.vertexConnected_three).2
    rw [Set.encard_singleton]
    exact by decide
  have hrot_out : ∀ z : D, M.vertOf z ∉ ({v} : Set M.Vert) → ρ' z = M.rot z := by
    intro z hz
    have hz1 : z ≠ d₁ := fun hEq ↦ hz (by rw [hEq]; rfl)
    have hz2 : z ≠ d₂ := fun hEq ↦ hz (by rw [hEq, ← hv]; rfl)
    simp [ρ', Equiv.swap_apply_of_ne_of_ne hz1 hz2]
  have hpre_grp : MulAction.IsPretransitive (Subgroup.closure ({ρ', M.inv} : Set (Perm D))) D := by
    let G : Subgroup (Perm D) := Subgroup.closure ({ρ', M.inv} : Set (Perm D))
    have hα_mem : M.inv ∈ G := Subgroup.subset_closure (by simp)
    have hto_out : ∀ z : D, ∃ z' : D, M.vertOf z' ∉ ({v} : Set M.Vert) ∧
        MulAction.orbitRel G D z z' := by
      intro z
      by_cases hzv : M.vertOf z = v
      · refine ⟨M.inv z, ?_,
          ⟨⟨M.inv, hα_mem⟩, by change M.inv (M.inv z) = z; exact M.inv_inv z⟩⟩
        rw [Set.mem_singleton_iff, ← hzv]
        exact M.vertOf_inv_ne z
      · exact ⟨z, hzv, (MulAction.orbitRel G D).iseqv.refl z⟩
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨x', hx', hxx'⟩ := hto_out x
    obtain ⟨y', hy', hyy'⟩ := hto_out y
    have hmid : MulAction.orbitRel G D x' y' :=
      sameOrbit_closure_of_induce_preconnected M.inv_involutive hpre_v hrot_out hx' hy'
    obtain ⟨g, hg⟩ := (MulAction.orbitRel G D).iseqv.trans
      ((MulAction.orbitRel G D).iseqv.trans hxx' hmid) ((MulAction.orbitRel G D).iseqv.symm hyy')
    exact ⟨g⁻¹, by change (g⁻¹ : G) • x = y; rw [← hg, inv_smul_smul]⟩
  exact not_isPretransitive_of_two_lt_dartEulerChar (by omega : 2 < dartEulerChar ρ' M.inv) hpre_grp

/-- **2-Transposition Lemma**: if two distinct faces `f₁ ≠ f₂` are both incident to two distinct
vertices `u ≠ v`, then there is an edge between `u` and `v` separating `f₁` and `f₂`. -/
theorem exists_shared_edge_of_two_common_verts {f₁ f₂ : M.Face} (hf : f₁ ≠ f₂)
    {u v : M.Vert} (huv : u ≠ v)
    (hu1 : M.Incident u f₁) (hu2 : M.Incident u f₂)
    (hv1 : M.Incident v f₁) (hv2 : M.Incident v f₂) :
    ∃ x : D, M.vertOf x = u ∧ M.vertOf (M.inv x) = v ∧
      ((M.faceOf x = f₁ ∧ M.faceOf (M.inv x) = f₂) ∨
        (M.faceOf x = f₂ ∧ M.faceOf (M.inv x) = f₁)) := by
  classical
  have : Nonempty D := M.nonempty_dart
  obtain ⟨d₁, hd₁u, hd₁f⟩ := hu1
  obtain ⟨d₂, hd₂u, hd₂f⟩ := hu2
  obtain ⟨e₁, he₁v, he₁f⟩ := hv1
  obtain ⟨e₂, he₂v, he₂f⟩ := hv2
  have hd_ne : d₁ ≠ d₂ := fun hEq ↦ hf (hd₁f.symm.trans (hEq ▸ hd₂f))
  have he_ne : e₁ ≠ e₂ := fun hEq ↦ hf (he₁f.symm.trans (hEq ▸ he₂f))
  let ρ₁ : Perm D := M.rot * Equiv.swap d₁ d₂
  let ρ₂ : Perm D := ρ₁ * Equiv.swap e₁ e₂
  have hrot₁ : orbitCount ρ₁ = orbitCount M.rot + 1 :=
    orbitCount_mul_swap_of_sameCycle hd_ne (M.vertOf_eq_iff.mp (hd₁u.trans hd₂u.symm))
  have he_sc₁ : ρ₁.SameCycle e₁ e₂ := by
    have hnea : ¬ M.rot.SameCycle e₁ d₁ := fun h ↦
      huv (hd₁u.symm.trans ((M.vertOf_eq_iff.mpr h).symm.trans he₁v))
    have hneb : ¬ M.rot.SameCycle e₁ d₂ := fun h ↦
      huv (hd₂u.symm.trans ((M.vertOf_eq_iff.mpr h).symm.trans he₁v))
    exact sameCycle_mul_swap_of_not_sameCycle_both hnea hneb
      (M.vertOf_eq_iff.mp (he₁v.trans he₂v.symm))
  have hrot₂ : orbitCount ρ₂ = orbitCount M.rot + 2 := by
    rw [orbitCount_mul_swap_of_sameCycle he_ne he_sc₁, hrot₁]
  have hdf_not : ¬ M.faceRot.SameCycle d₁ d₂ := fun h ↦
    hf (hd₁f.symm.trans ((M.faceOf_eq_iff.mpr h).trans hd₂f))
  have hface₁ : orbitCount (M.inv * ρ₁) + 1 = orbitCount M.faceRot := by
    have : M.inv * ρ₁ = M.faceRot * Equiv.swap d₁ d₂ := by simp [ρ₁, faceRot, mul_assoc]
    rw [this]
    exact orbitCount_mul_swap_add_one_of_not_sameCycle hdf_not
  have he_sc_face₁ : (M.inv * ρ₁).SameCycle e₁ e₂ := by
    have : M.inv * ρ₁ = M.faceRot * Equiv.swap d₁ d₂ := by simp [ρ₁, faceRot, mul_assoc]
    rw [this]
    exact sameCycle_mul_swap_of_not_sameCycle hdf_not
      (M.faceOf_eq_iff.mp (he₁f.trans hd₁f.symm)) (M.faceOf_eq_iff.mp (he₂f.trans hd₂f.symm))
  have hface₂ : orbitCount (M.inv * ρ₂) = orbitCount M.faceRot := by
    have : M.inv * ρ₂ = (M.inv * ρ₁) * Equiv.swap e₁ e₂ := by simp [ρ₂, mul_assoc]
    rw [this, orbitCount_mul_swap_of_sameCycle he_ne he_sc_face₁]
    omega
  have hχ : dartEulerChar ρ₂ M.inv = 4 := by
    have h2 := M.eulerChar_eq_two
    rw [dartEulerChar_def] at h2 ⊢
    change (orbitCount ρ₂ : ℤ) - involutionEdgeCount M.inv + orbitCount (M.inv * ρ₂) = 4
    change (orbitCount M.rot : ℤ) - involutionEdgeCount M.inv + orbitCount M.faceRot = 2 at h2
    omega
  have hnot_pre : ¬ MulAction.IsPretransitive (Subgroup.closure ({ρ₂, M.inv} : Set (Perm D))) D :=
    not_isPretransitive_of_two_lt_dartEulerChar (by omega)
  let G : Subgroup (Perm D) := Subgroup.closure ({ρ₂, M.inv} : Set (Perm D))
  have hρ₂_mem : ρ₂ ∈ G := Subgroup.subset_closure (by simp)
  have hα_mem : M.inv ∈ G := Subgroup.subset_closure (by simp)
  let S : Set M.Vert := {u, v}
  have hpre_S : (M.graph.induce Sᶜ).Preconnected := by
    apply (isVertexConnected_iff.mp M.vertexConnected_three).2
    have hle : S.encard ≤ 2 := by
      calc S.encard ≤ ({v} : Set M.Vert).encard + 1 := Set.encard_insert_le {v} u
        _ = 2 := by rw [Set.encard_singleton]; rfl
    exact lt_of_le_of_lt hle (by decide)
  have hrot_out : ∀ z : D, M.vertOf z ∉ S → ρ₂ z = M.rot z := by
    intro z hz
    have hz1 : z ≠ d₁ := fun h ↦ hz (by simp [S, h, hd₁u])
    have hz2 : z ≠ d₂ := fun h ↦ hz (by simp [S, h, hd₂u])
    have hz3 : z ≠ e₁ := fun h ↦ hz (by simp [S, h, he₁v])
    have hz4 : z ≠ e₂ := fun h ↦ hz (by simp [S, h, he₂v])
    simp [ρ₂, ρ₁, Equiv.swap_apply_of_ne_of_ne hz3 hz4, Equiv.swap_apply_of_ne_of_ne hz1 hz2]
  have ⟨z₀, hz₀⟩ : ∃ z₀ : D, M.vertOf z₀ ∉ S := by
    by_contra hall
    push Not at hall
    have hfin : Finite M.Vert := Quotient.finite _
    have hsub : (Set.univ : Set M.Vert) ⊆ S := fun w _ ↦
      Quotient.inductionOn w fun z ↦ hall z
    have h4 := M.four_le_natCard_vert
    have hle : Nat.card M.Vert ≤ 2 := by
      have : (Set.univ : Set M.Vert).ncard ≤ S.ncard := Set.ncard_le_ncard hsub (Set.toFinite S)
      rw [Set.ncard_univ] at this
      have hS2 : S.ncard ≤ 2 := by
        calc S.ncard ≤ ({v} : Set M.Vert).ncard + 1 := Set.ncard_insert_le u {v}
          _ = 2 := by rw [Set.ncard_singleton]
      exact this.trans hS2
    omega
  have ⟨x₀, hx₀⟩ : ∃ x₀ : D, ¬ MulAction.orbitRel G D x₀ z₀ := by
    by_contra hall
    push Not at hall
    apply hnot_pre
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨g, hg⟩ := (MulAction.orbitRel G D).iseqv.trans
      (hall a) ((MulAction.orbitRel G D).iseqv.symm (hall b))
    exact ⟨g⁻¹, by change (g⁻¹ : G) • a = b; rw [← hg, inv_smul_smul]⟩
  have hinS : ∀ y : D, MulAction.orbitRel G D x₀ y → M.vertOf y ∈ S := by
    intro y hy
    by_contra hout
    exact hx₀ ((MulAction.orbitRel G D).iseqv.trans hy
      (sameOrbit_closure_of_induce_preconnected M.inv_involutive hpre_S hrot_out hout hz₀))
  have hx₀S : M.vertOf x₀ ∈ S := hinS x₀ ((MulAction.orbitRel G D).iseqv.refl x₀)
  have hx₀_invS : M.vertOf (M.inv x₀) ∈ S :=
    hinS (M.inv x₀) ⟨⟨M.inv, hα_mem⟩, by change M.inv (M.inv x₀) = x₀; exact M.inv_inv x₀⟩
  obtain ⟨x, hxu, hxv, hxor⟩ : ∃ x : D, M.vertOf x = u ∧ M.vertOf (M.inv x) = v ∧
      MulAction.orbitRel G D x₀ x := by
    rcases hx₀S with h1 | h1
    · rcases hx₀_invS with h2 | h2
      · exact absurd (h2.trans h1.symm) (M.vertOf_inv_ne x₀)
      · exact ⟨x₀, h1, h2, (MulAction.orbitRel G D).iseqv.refl x₀⟩
    · rcases hx₀_invS with h2 | h2
      · exact ⟨M.inv x₀, h2, by simpa using h1,
          ⟨⟨M.inv, hα_mem⟩, by change M.inv (M.inv x₀) = x₀; exact M.inv_inv x₀⟩⟩
      · exact absurd (h2.trans h1.symm) (M.vertOf_inv_ne x₀)
  have hρ₂_x : ρ₂ x = x := by
    have horb1 : MulAction.orbitRel G D x₀ (ρ₂ x) :=
      (MulAction.orbitRel G D).iseqv.trans hxor
        ⟨⟨ρ₂⁻¹, inv_mem hρ₂_mem⟩, by change ρ₂⁻¹ (ρ₂ x) = x; simp⟩
    have horb2 : MulAction.orbitRel G D x₀ (M.inv (ρ₂ x)) :=
      (MulAction.orbitRel G D).iseqv.trans horb1
        ⟨⟨M.inv, hα_mem⟩, by change M.inv (M.inv (ρ₂ x)) = ρ₂ x; exact M.inv_inv _⟩
    have hρ₂u : M.vertOf (ρ₂ x) = u := by
      have hxne1 : x ≠ e₁ := fun h ↦ huv (hxu.symm.trans (h ▸ he₁v))
      have hxne2 : x ≠ e₂ := fun h ↦ huv (hxu.symm.trans (h ▸ he₂v))
      have hstep : ρ₂ x = M.rot (Equiv.swap d₁ d₂ x) := by
        simp [ρ₂, ρ₁, Equiv.swap_apply_of_ne_of_ne hxne1 hxne2]
      rw [hstep, M.vertOf_rot]
      by_cases h1 : x = d₁
      · rw [h1, Equiv.swap_apply_left]; exact hd₂u
      · by_cases h2 : x = d₂
        · rw [h2, Equiv.swap_apply_right]; exact hd₁u
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hxu
    have hρ₂v : M.vertOf (M.inv (ρ₂ x)) = v := by
      rcases hinS (M.inv (ρ₂ x)) horb2 with h1 | h1
      · exact absurd (h1.trans hρ₂u.symm) (M.vertOf_inv_ne (ρ₂ x))
      · exact h1
    exact M.no_parallel (ρ₂ x) x (M.vertOf_eq_iff.mp (hρ₂u.trans hxu.symm))
      (M.vertOf_eq_iff.mp (hρ₂v.trans hxv.symm))
  have hxne1 : x ≠ e₁ := fun h ↦ huv (hxu.symm.trans (h ▸ he₁v))
  have hxne2 : x ≠ e₂ := fun h ↦ huv (hxu.symm.trans (h ▸ he₂v))
  have hstep : M.rot (Equiv.swap d₁ d₂ x) = x := by
    simpa [ρ₂, ρ₁, Equiv.swap_apply_of_ne_of_ne hxne1 hxne2] using hρ₂_x
  refine ⟨x, hxu, hxv, ?_⟩
  by_cases h1 : x = d₁
  · subst h1
    rw [Equiv.swap_apply_left] at hstep
    left
    refine ⟨hd₁f, ?_⟩
    calc M.faceOf (M.inv x) = M.faceOf (M.faceRot d₂) := by simp [faceRot, hstep]
      _ = M.faceOf d₂ := M.faceOf_faceRot d₂
      _ = f₂ := hd₂f
  · by_cases h2 : x = d₂
    · subst h2
      rw [Equiv.swap_apply_right] at hstep
      right
      refine ⟨hd₂f, ?_⟩
      calc M.faceOf (M.inv x) = M.faceOf (M.faceRot d₁) := by simp [faceRot, hstep]
        _ = M.faceOf d₁ := M.faceOf_faceRot d₁
        _ = f₁ := hd₁f
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2] at hstep
      exact absurd hstep (M.rot_ne_self x)

/-- Two distinct faces share at most $2$ vertices. -/
theorem common_verts_subsingleton_or_pair {f₁ f₂ : M.Face} (hf : f₁ ≠ f₂)
    {u v w : M.Vert}
    (hu1 : M.Incident u f₁) (hu2 : M.Incident u f₂)
    (hv1 : M.Incident v f₁) (hv2 : M.Incident v f₂)
    (hw1 : M.Incident w f₁) (hw2 : M.Incident w f₂) :
    u = v ∨ u = w ∨ v = w := by
  by_contra hne
  push Not at hne
  rcases hne with ⟨huv, huw, hvw⟩
  obtain ⟨x, hxu, hxv, hx_f⟩ := M.exists_shared_edge_of_two_common_verts hf huv hu1 hu2 hv1 hv2
  obtain ⟨y, hyu, hyw, hy_f⟩ := M.exists_shared_edge_of_two_common_verts hf huw hu1 hu2 hw1 hw2
  obtain ⟨x', hx'1, hx'2, hx'_set⟩ : ∃ x' : D, M.faceOf x' = f₁ ∧ M.faceOf (M.inv x') = f₂ ∧
      (M.vertOf x' = u ∧ M.vertOf (M.inv x') = v ∨
        M.vertOf x' = v ∧ M.vertOf (M.inv x') = u) := by
    rcases hx_f with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨x, h1, h2, Or.inl ⟨hxu, hxv⟩⟩
    · exact ⟨M.inv x, h2, by simpa using h1, Or.inr ⟨hxv, by simpa using hxu⟩⟩
  obtain ⟨y', hy'1, hy'2, hy'_set⟩ : ∃ y' : D, M.faceOf y' = f₁ ∧ M.faceOf (M.inv y') = f₂ ∧
      (M.vertOf y' = u ∧ M.vertOf (M.inv y') = w ∨
        M.vertOf y' = w ∧ M.vertOf (M.inv y') = u) := by
    rcases hy_f with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨y, h1, h2, Or.inl ⟨hyu, hyw⟩⟩
    · exact ⟨M.inv y, h2, by simpa using h1, Or.inr ⟨hyw, by simpa using hyu⟩⟩
  have hxy : x' = y' :=
    M.dual_no_parallel x' y' (M.faceOf_eq_iff.mp (hx'1.trans hy'1.symm))
      (M.faceOf_eq_iff.mp (hx'2.trans hy'2.symm))
  subst hxy
  rcases hx'_set with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hy'_set with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact hvw (h2.symm.trans h4)
  · exact huw (h1.symm.trans h3)
  · exact huv (h3.symm.trans h1)
  · exact hvw (h1.symm.trans h3)

/-- Both endpoints of any dart are incident to its face. -/
theorem incident_vertOf_faceOf (d : D) : M.Incident (M.vertOf d) (M.faceOf d) :=
  ⟨d, rfl, rfl⟩

theorem incident_vertOf_inv_faceOf (d : D) : M.Incident (M.vertOf (M.inv d)) (M.faceOf d) :=
  ⟨M.rot⁻¹ (M.inv d), M.vertOf_rot_inv (M.inv d), by
    calc M.faceOf (M.rot⁻¹ (M.inv d))
        = M.faceOf (M.faceRot (M.rot⁻¹ (M.inv d))) := (M.faceOf_faceRot _).symm
      _ = M.faceOf d := by simp [faceRot]⟩

theorem incident_vertOf_faceOf_inv (d : D) : M.Incident (M.vertOf d) (M.faceOf (M.inv d)) :=
  ⟨M.rot⁻¹ d, M.vertOf_rot_inv d, by
    calc M.faceOf (M.rot⁻¹ d)
        = M.faceOf (M.faceRot (M.rot⁻¹ d)) := (M.faceOf_faceRot _).symm
      _ = M.faceOf (M.inv d) := by simp [faceRot]⟩

/-- The dual graph of a polyhedral map is $3$-vertex-connected. -/
theorem dualGraph_isVertexConnected_three : M.dualGraph.IsVertexConnected 3 := by
  classical
  have hfinV : Finite M.Vert := Quotient.finite _
  have hfinF : Finite M.Face := Quotient.finite _
  let : Fintype M.Vert := Fintype.ofFinite M.Vert
  let : Fintype M.Face := Fintype.ofFinite M.Face
  have hcard4 : 4 ≤ Fintype.card M.Face := by
    obtain ⟨d₀⟩ := M.nonempty_dart
    let f₀ := M.faceOf d₀
    let D₀ : Finset D := Finset.univ.filter fun d : D ↦ M.faceOf d = f₀
    let S : Finset M.Face := D₀.image fun d : D ↦ M.faceOf (M.inv d)
    have hD₀_card : 3 ≤ D₀.card := by
      have h := M.three_le_faceSize f₀
      rw [faceSize] at h
      have hEq : (D₀ : Set D) = {d : D | M.faceOf d = f₀} := by ext d; simp [D₀]
      rwa [← hEq, Set.ncard_coe_finset] at h
    have hSinj : Set.InjOn (fun d : D ↦ M.faceOf (M.inv d)) (D₀ : Set D) := fun x hx y hy hEq ↦ by
      simp only [D₀, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      exact M.dual_no_parallel x y (M.faceOf_eq_iff.mp (hx.trans hy.symm)) (M.faceOf_eq_iff.mp hEq)
    have hScard : 3 ≤ S.card := by
      rw [Finset.card_image_of_injOn hSinj]
      exact hD₀_card
    have hf₀_notMem : f₀ ∉ S := by
      intro hm
      obtain ⟨d, hd, hEq⟩ := Finset.mem_image.mp hm
      exact M.dual_no_loops d (M.faceOf_eq_iff.mp ((Finset.mem_filter.mp hd).2.trans hEq.symm))
    have hle : (insert f₀ S).card ≤ Fintype.card M.Face := Finset.card_le_univ _
    rw [Finset.card_insert_of_notMem hf₀_notMem] at hle
    omega
  rw [isVertexConnected_iff]
  refine ⟨?_, ?_⟩
  · rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast hcard4
  · intro S hS
    have hSfin : S.Finite := Set.toFinite S
    have hScard : S.ncard ≤ 2 := by
      have : S.encard < 3 := hS
      rw [← hSfin.cast_ncard_eq] at this
      have : S.ncard < 3 := by exact_mod_cast this
      omega
    let B : Set M.Vert :=
      {v : M.Vert | ∃ f₁ ∈ S, ∃ f₂ ∈ S, f₁ ≠ f₂ ∧ M.Incident v f₁ ∧ M.Incident v f₂}
    have hBfin : B.Finite := Set.toFinite B
    have hBcard : B.encard < 3 := by
      have hB_le : B.ncard ≤ 2 := by
        by_cases h2 : ∃ f₁ ∈ S, ∃ f₂ ∈ S, f₁ ≠ f₂
        · obtain ⟨f₁, hf₁, f₂, hf₂, hne⟩ := h2
          have hSsub : S ⊆ {f₁, f₂} := by
            intro g hg
            by_contra hnot
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hnot
            push Not at hnot
            have h3 : ({f₁, f₂, g} : Finset M.Face).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
                Finset.card_singleton]
              · simp [Ne.symm hnot.2]
              · simp [hne, Ne.symm hnot.1]
            have hsub3 : (({f₁, f₂, g} : Finset M.Face) : Set M.Face) ⊆ S := by
              intro x hx
              simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
                Set.mem_singleton_iff] at hx
              rcases hx with rfl | rfl | rfl <;> assumption
            have hle3 : 3 ≤ S.ncard := by
              have := Set.ncard_le_ncard hsub3 hSfin
              rwa [Set.ncard_coe_finset, h3] at this
            omega
          have hBsub : B ⊆ {v : M.Vert | M.Incident v f₁ ∧ M.Incident v f₂} := by
            rintro v ⟨g₁, hg₁, g₂, hg₂, hgne, hi1, hi2⟩
            rcases hSsub hg₁ with rfl | rfl <;> rcases hSsub hg₂ with rfl | rfl
            · exact absurd rfl hgne
            · exact ⟨hi1, hi2⟩
            · exact ⟨hi2, hi1⟩
            · exact absurd rfl hgne
          by_contra hgt
          push Not at hgt
          have h3 : 3 ≤ hBfin.toFinset.card := by
            rw [← Set.ncard_eq_toFinset_card B hBfin]; omega
          obtain ⟨u, hu, v, hv, w, hw, huv, huw, hvw⟩ :=
            Finset.two_lt_card.mp (by omega : 2 < hBfin.toFinset.card)
          rw [Set.Finite.mem_toFinset] at hu hv hw
          rcases M.common_verts_subsingleton_or_pair hne (hBsub hu).1 (hBsub hu).2
            (hBsub hv).1 (hBsub hv).2 (hBsub hw).1 (hBsub hw).2 with rfl | rfl | rfl
          · exact huv rfl
          · exact huw rfl
          · exact hvw rfl
        · push Not at h2
          have hBemp : B = ∅ := by
            ext v; simp only [B, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨f₁, hf₁, f₂, hf₂, hne, _, _⟩
            exact hne (h2 f₁ hf₁ f₂ hf₂)
          rw [hBemp, Set.ncard_empty]; omega
      rw [← hBfin.cast_ncard_eq]
      exact_mod_cast (by omega : B.ncard < 3)
    have hstar_reach : ∀ (v : M.Vert), v ∉ B →
        ∀ (d₁ d₂ : D), M.vertOf d₁ = v → M.vertOf d₂ = v →
          (hf₁ : M.faceOf d₁ ∈ Sᶜ) → (hf₂ : M.faceOf d₂ ∈ Sᶜ) →
            (M.dualGraph.induce Sᶜ).Reachable ⟨M.faceOf d₁, hf₁⟩ ⟨M.faceOf d₂, hf₂⟩ := by
      intro v hvB d₁ d₂ hd₁ hd₂ hf₁ hf₂
      have hstep_adj : ∀ d : D, M.dualGraph.Adj (M.faceOf d) (M.faceOf (M.rot d)) := by
        intro d
        have hEq : M.faceOf d = M.faceOf (M.inv (M.rot d)) := by
          change M.faceOf d = M.faceOf (M.faceRot d)
          exact (M.faceOf_faceRot d).symm
        rw [hEq]
        exact (dartGraph_adj_iff M.inv_involutive).mpr
          ⟨fun h ↦ M.dual_no_loops (M.rot d) (M.faceOf_eq_iff.mp h).symm,
            M.inv (M.rot d), rfl, by simp [faceOf]⟩
      have hsc : M.rot.SameCycle d₁ d₂ := M.vertOf_eq_iff.mp (hd₁.trans hd₂.symm)
      have hf_ex : ∃ k : ℕ, (M.rot ^ k) d₁ = d₂ := sameCycle_iff_exists_nat_pow.mp hsc
      let kf := Nat.find hf_ex
      have hkf : (M.rot ^ kf) d₁ = d₂ := Nat.find_spec hf_ex
      have hb_ex : ∃ k : ℕ, (M.rot ^ k) d₂ = d₁ := sameCycle_iff_exists_nat_pow.mp hsc.symm
      let kb := Nat.find hb_ex
      have hkb : (M.rot ^ kb) d₂ = d₁ := Nat.find_spec hb_ex
      have hwalk_fwd : ∀ (a : D) (n : ℕ) (hall : ∀ i ≤ n, M.faceOf ((M.rot ^ i) a) ∈ Sᶜ),
          (M.dualGraph.induce Sᶜ).Reachable
            ⟨M.faceOf a, hall 0 (Nat.zero_le n)⟩
            ⟨M.faceOf ((M.rot ^ n) a), hall n le_rfl⟩ := by
        intro a n
        induction n with
        | zero => intro _; rfl
        | succ n ih =>
          intro hall
          have h1 := ih (fun i hi ↦ hall i (Nat.le_succ_of_le hi))
          have hadj_raw :
              M.dualGraph.Adj (M.faceOf ((M.rot ^ n) a)) (M.faceOf ((M.rot ^ (n + 1)) a)) := by
            rw [pow_succ', Perm.mul_apply]
            exact hstep_adj _
          have hadj : (M.dualGraph.induce Sᶜ).Adj
              ⟨M.faceOf ((M.rot ^ n) a), hall n (Nat.le_succ n)⟩
              ⟨M.faceOf ((M.rot ^ (n + 1)) a), hall (n + 1) le_rfl⟩ := hadj_raw
          exact h1.trans hadj.reachable
      by_cases hfwd : ∀ i ≤ kf, M.faceOf ((M.rot ^ i) d₁) ∈ Sᶜ
      · have hr := hwalk_fwd d₁ kf hfwd
        simpa [hkf] using hr
      · push Not at hfwd
        obtain ⟨i₀, hi₀_le, hi₀_mem⟩ := hfwd
        rw [Set.notMem_compl_iff] at hi₀_mem
        have hbwd : ∀ j ≤ kb, M.faceOf ((M.rot ^ j) d₂) ∈ Sᶜ := by
          intro j hj_le hj_S
          let x := (M.rot ^ i₀) d₁
          let y := (M.rot ^ j) d₂
          have hxv : M.vertOf x = v :=
            (M.vertOf_eq_iff.mpr (Perm.SameCycle.symm ⟨i₀, by simp [x]⟩)).trans hd₁
          have hyv : M.vertOf y = v :=
            (M.vertOf_eq_iff.mpr (Perm.SameCycle.symm ⟨j, by simp [y]⟩)).trans hd₂
          have hf_eq : M.faceOf x = M.faceOf y := by
            by_contra hne
            exact hvB
              ⟨M.faceOf x, hi₀_mem, M.faceOf y, hj_S, hne, ⟨x, hxv, rfl⟩, ⟨y, hyv, rfl⟩⟩
          have hxy : x = y := M.same_vert_same_face_eq (hxv.trans hyv.symm) hf_eq
          have hi₀_pos : 0 < i₀ := by
            by_contra h0; have : i₀ = 0 := by omega
            subst this; exact hf₁ (by simpa [x] using hi₀_mem)
          have hi₀_lt : i₀ < kf := lt_of_le_of_ne hi₀_le fun hEq ↦ by
            subst hEq; exact hf₂ (by simpa [x, hkf] using hi₀_mem)
          have hj_pos : 0 < j := by
            by_contra h0; have : j = 0 := by omega
            subst this; exact hf₂ (by simpa [y] using hj_S)
          have hj_lt : j < kb := lt_of_le_of_ne hj_le fun hEq ↦ by
            subst hEq; exact hf₁ (by simpa [y, hkb] using hj_S)
          rcases le_or_gt i₀ j with hij | hji
          · have h1 : (M.rot ^ (j - i₀)) d₂ = d₁ := by
              have hEq : (M.rot ^ i₀) ((M.rot ^ (j - i₀)) d₂) = (M.rot ^ i₀) d₁ := by
                rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hij]; exact hxy.symm
              exact (M.rot ^ i₀).injective hEq
            exact Nat.find_min hb_ex (by omega : j - i₀ < kb) h1
          · have h1 : (M.rot ^ (i₀ - j)) d₁ = d₂ := by
              have hEq : (M.rot ^ j) ((M.rot ^ (i₀ - j)) d₁) = (M.rot ^ j) d₂ := by
                rw [← Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hji)]; exact hxy
              exact (M.rot ^ j).injective hEq
            exact Nat.find_min hf_ex (by omega : i₀ - j < kf) h1
        have hr := hwalk_fwd d₂ kb hbwd
        exact (by simpa [hkb] using hr :
          (M.dualGraph.induce Sᶜ).Reachable ⟨M.faceOf d₂, hf₂⟩ ⟨M.faceOf d₁, hf₁⟩).symm
    intro f₁ f₂
    have hex_vert : ∀ f : M.Face, ∃ d : D, M.faceOf d = f ∧ M.vertOf d ∉ B := by
      intro f
      let Fdarts : Finset D := Finset.univ.filter fun d : D ↦ M.faceOf d = f
      let Fverts : Finset M.Vert := Fdarts.image M.vertOf
      have hcard_f : 3 ≤ Fdarts.card := by
        have h := M.three_le_faceSize f
        rw [faceSize] at h
        have hEq : (Fdarts : Set D) = {d : D | M.faceOf d = f} := by ext d; simp [Fdarts]
        rwa [← hEq, Set.ncard_coe_finset] at h
      have hB_le2 : hBfin.toFinset.card ≤ 2 := by
        have : B.ncard < 3 := by
          rw [← hBfin.cast_ncard_eq] at hBcard
          exact_mod_cast hBcard
        rw [← Set.ncard_eq_toFinset_card B hBfin]
        omega
      have hFv_card : 3 ≤ Fverts.card := by
        have hinj : Set.InjOn M.vertOf (Fdarts : Set D) := fun x hx y hy hEq ↦ by
          simp only [Fdarts, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
          exact M.same_vert_same_face_eq hEq (hx.trans hy.symm)
        rwa [Finset.card_image_of_injOn hinj]
      have hnot_sub : ¬ Fverts ⊆ hBfin.toFinset := fun hsub ↦ by
        have := Finset.card_le_card hsub
        omega
      obtain ⟨v, hvF, hvB⟩ := Finset.not_subset.mp hnot_sub
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hvF
      exact ⟨d, (Finset.mem_filter.mp hd).2, fun h ↦ hvB (hBfin.mem_toFinset.mpr h)⟩
    obtain ⟨d₁, hd₁f, hd₁B⟩ := hex_vert f₁.val
    obtain ⟨d₂, hd₂f, hd₂B⟩ := hex_vert f₂.val
    have hpre_B : (M.graph.induce Bᶜ).Preconnected :=
      (isVertexConnected_iff.mp M.vertexConnected_three).2 hBcard
    obtain ⟨w⟩ := hpre_B ⟨M.vertOf d₁, hd₁B⟩ ⟨M.vertOf d₂, hd₂B⟩
    have hlift : ∀ {u v : {x : M.Vert // x ∈ Bᶜ}}, ((M.graph.induce Bᶜ).Walk u v) →
        ∀ {x y : D}, M.vertOf x = u.val → M.vertOf y = v.val →
          (hxS : M.faceOf x ∈ Sᶜ) → (hyS : M.faceOf y ∈ Sᶜ) →
            (M.dualGraph.induce Sᶜ).Reachable ⟨M.faceOf x, hxS⟩ ⟨M.faceOf y, hyS⟩ := by
      intro u v p
      induction p with
      | @nil u =>
        intro x y hx hy hxS hyS
        exact hstar_reach u.val u.property x y hx hy hxS hyS
      | @cons u v w hadj q ih =>
        intro x y hx hy hxS hyS
        obtain ⟨_, e, heu, hev⟩ := M.graph_adj_iff.mp hadj
        change M.vertOf e = u.val at heu
        change M.vertOf (M.inv e) = v.val at hev
        have he_or : M.faceOf e ∈ Sᶜ ∨ M.faceOf (M.inv e) ∈ Sᶜ := by
          by_contra hboth
          push Not at hboth
          rw [Set.notMem_compl_iff, Set.notMem_compl_iff] at hboth
          exact u.property ⟨M.faceOf e, hboth.1, M.faceOf (M.inv e), hboth.2,
            fun hEq ↦ M.dual_no_loops e (M.faceOf_eq_iff.mp hEq),
            heu ▸ M.incident_vertOf_faceOf e, heu ▸ M.incident_vertOf_faceOf_inv e⟩
        rcases he_or with heS | heiS
        · let e' := M.rot⁻¹ (M.inv e)
          have he'v : M.vertOf e' = v.val := (M.vertOf_rot_inv (M.inv e)).trans hev
          have he'f : M.faceOf e' = M.faceOf e := by
            calc M.faceOf e' = M.faceOf (M.faceRot e') := (M.faceOf_faceRot _).symm
              _ = M.faceOf e := by simp [e', faceRot]
          have h1 := hstar_reach u.val u.property x e hx heu hxS heS
          have h2 := ih he'v hy (he'f ▸ heS) hyS
          have h2' : (M.dualGraph.induce Sᶜ).Reachable ⟨M.faceOf e, heS⟩ ⟨M.faceOf y, hyS⟩ := by
            simpa [he'f] using h2
          exact h1.trans h2'
        · let e' := M.rot⁻¹ e
          have he'u : M.vertOf e' = u.val := (M.vertOf_rot_inv e).trans heu
          have he'f : M.faceOf e' = M.faceOf (M.inv e) := by
            calc M.faceOf e' = M.faceOf (M.faceRot e') := (M.faceOf_faceRot _).symm
              _ = M.faceOf (M.inv e) := by simp [e', faceRot]
          have h1 := hstar_reach u.val u.property x e' hx he'u hxS (he'f ▸ heiS)
          have h1' :
              (M.dualGraph.induce Sᶜ).Reachable ⟨M.faceOf x, hxS⟩ ⟨M.faceOf (M.inv e), heiS⟩ := by
            simpa [he'f] using h1
          have h2 := ih hev hy heiS hyS
          exact h1'.trans h2
    have hr := hlift w rfl rfl (hd₁f ▸ f₁.property) (hd₂f ▸ f₂.property)
    simpa [hd₁f, hd₂f] using hr

/-- **Poincaré Dual Polyhedral Map**: exchanges vertices (`rot`) and faces (`inv * rot`) while
keeping the exact same dart type `D` and edge involution `inv`. -/
def dual : PolyhedralMap D where
  rot := M.faceRot
  inv := M.inv
  inv_involutive := M.inv_involutive
  inv_ne_self := M.inv_ne_self
  pretransitive := by
    have hsub : Subgroup.closure ({M.faceRot, M.inv} : Set (Perm D)) =
        Subgroup.closure ({M.rot, M.inv} : Set (Perm D)) := by
      apply le_antisymm
      · rw [Subgroup.closure_le]
        rintro g (rfl | rfl)
        · exact mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
        · exact Subgroup.subset_closure (by simp)
      · rw [Subgroup.closure_le]
        rintro g (rfl | rfl)
        · have : M.rot = M.inv * M.faceRot := by simp [faceRot, ← mul_assoc]
          rw [this]
          exact mul_mem (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))
        · exact Subgroup.subset_closure (by simp)
    have hpre := M.pretransitive
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨⟨g, hg⟩, hgx⟩ := hpre.exists_smul_eq x y
    exact ⟨⟨g, hsub.symm ▸ hg⟩, hgx⟩
  eulerChar_eq_two := by
    rw [faceRot, dartEulerChar_mul_left M.inv_involutive M.rot, M.eulerChar_eq_two]
  no_loops := M.dual_no_loops
  no_parallel := M.dual_no_parallel
  vertexConnected_three := M.dualGraph_isVertexConnected_three

@[simp]
theorem dual_rot : M.dual.rot = M.faceRot := rfl

@[simp]
theorem dual_inv : M.dual.inv = M.inv := rfl

@[simp]
theorem dual_faceRot : M.dual.faceRot = M.rot := by
  simp [dual, faceRot, ← mul_assoc]

@[simp]
theorem dual_dual : M.dual.dual = M := by
  cases M with
  | mk rot inv hinv _ _ _ _ _ _ =>
    have hinv2 : inv * inv = 1 := Equiv.ext hinv
    simp [dual, faceRot, ← mul_assoc, hinv2]

end PolyhedralMap

end PolyhedralMapCore

end SimpleGraph
