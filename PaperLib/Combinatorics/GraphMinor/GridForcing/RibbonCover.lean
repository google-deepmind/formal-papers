module

public import PaperLib.Combinatorics.GraphMinor.GridForcing.RibbonGenus
import PaperLib.Combinatorics.RibbonGraph.Contraction

/-!
# Ribbon-Graph Thickenings and Non-Planar Erdős–Pósa Failure

Given any finite simple graph `H` and integer `M`, we construct a finite simple graph `G`
(a ribbon-graph thickening of an optimal rotation system on `H`, together with replicated isolated
vertices) satisfying:
1. `G.graphGenus ≤ H.graphGenus`;
2. for every vertex set `X` of size `X.ncard ≤ M`, `IsMinor H (G.induce Xᶜ)`.

Combined with `SimpleGraph.graphGenus_sum` and `SimpleGraph.IsMinor.graphGenus_le`, this proves
the converse direction of the Planar-Minor Erdős–Pósa Theorem for every positive-genus graph:
no finite simple graph with `0 < H.graphGenus` has the Erdős–Pósa property for minors.
-/

@[expose] public section

open TauCeti Equiv Equiv.Perm MulAction

namespace SimpleGraph

universe u v

private lemma exists_pow_eq_of_sameCycle {X : Type*} [Finite X] {ρ : Perm X} {a b : X}
    (h : ρ.SameCycle a b) : ∃ m : ℕ, (ρ ^ m) a = b := by
  obtain ⟨k, hk⟩ := h
  have hord : 0 < orderOf ρ := orderOf_pos_iff.mpr (isOfFinOrder_of_finite ρ)
  let r : ℤ := k % (orderOf ρ : ℤ)
  have hr0 : 0 ≤ r := Int.emod_nonneg k (by positivity)
  refine ⟨r.toNat, ?_⟩
  rw [← zpow_natCast, Int.toNat_of_nonneg hr0,
    zpow_mod_orderOf, hk]

private lemma orbitRel_closure_le {X Y : Type*} {ρ₁ α₁ : Perm X} {ρ₂ α₂ : Perm Y}
    (f : X → Y) (hρ : ∀ x, orbitRel (Subgroup.closure {ρ₂, α₂}) Y (f (ρ₁ x)) (f x))
    (hα : ∀ x, orbitRel (Subgroup.closure {ρ₂, α₂}) Y (f (α₁ x)) (f x)) :
    ∀ g ∈ Subgroup.closure ({ρ₁, α₁} : Set (Perm X)),
      ∀ x, orbitRel (Subgroup.closure {ρ₂, α₂}) Y (f (g x)) (f x) := fun g hg ↦ by
  let H₂ := Subgroup.closure ({ρ₂, α₂} : Set (Perm Y))
  refine Subgroup.closure_induction ?_ (fun _ ↦ ⟨1, rfl⟩)
    (fun a b _ _ ha hb x ↦ (orbitRel H₂ Y).trans (ha (b x)) (hb x))
    (fun a _ ha x ↦ by
      have h := ha (a⁻¹ x); simp only [Perm.coe_inv, Equiv.apply_symm_apply] at h
      exact (orbitRel H₂ Y).symm h) hg
  rintro t (ht | ht) x
  · rw [ht]; exact hρ x
  · rw [Set.mem_singleton_iff.mp ht]; exact hα x

private def thickNext {W : Type*} {H : SimpleGraph W} (ρ : Perm H.Dart) (N : ℕ) (hN : 0 < N) :
    Perm (H.Dart × Fin N) where
  toFun p := if h : p.2.val + 1 < N then (p.1, ⟨p.2.val + 1, h⟩) else (ρ p.1, ⟨0, hN⟩)
  invFun p := if h : 0 < p.2.val then (p.1, ⟨p.2.val - 1, by omega⟩)
    else (ρ⁻¹ p.1, ⟨N - 1, by omega⟩)
  left_inv := fun ⟨d, ⟨j, hj⟩⟩ ↦ by
    dsimp only
    by_cases h : j + 1 < N
    · simp only [h, ↓reduceDIte, Nat.zero_lt_succ, Nat.add_sub_cancel]
    · simp only [h, ↓reduceDIte, lt_self_iff_false, Perm.coe_inv, Equiv.symm_apply_apply]
      exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
  right_inv := fun ⟨d, ⟨j, hj⟩⟩ ↦ by
    dsimp only
    by_cases h : 0 < j
    · have h1 : j - 1 + 1 < N := by omega
      simp only [h, h1, ↓reduceDIte]
      exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
    · have h1 : ¬ (N - 1 + 1 < N) := by omega
      simp only [h, h1, ↓reduceDIte, Perm.coe_inv, Equiv.apply_symm_apply]
      exact Prod.ext rfl (Fin.ext (by dsimp only; omega))

private lemma thickNext_apply {W : Type*} {H : SimpleGraph W} (ρ : Perm H.Dart) {N : ℕ}
    (hN : 0 < N) (p : H.Dart × Fin N) :
    thickNext ρ N hN p =
      if h : p.2.val + 1 < N then (p.1, ⟨p.2.val + 1, h⟩) else (ρ p.1, ⟨0, hN⟩) := rfl

private lemma thickNext_fst {W : Type*} {H : SimpleGraph W} {ρ : Perm H.Dart}
    (hρ : IsGraphRotation H ρ) {N : ℕ} (hN : 0 < N) (p : H.Dart × Fin N) :
    (thickNext ρ N hN p).1.fst = p.1.fst := by
  rw [thickNext_apply]; split_ifs
  · rfl
  · exact hρ.fst_apply p.1

private lemma thickNext_ne {W : Type*} {H : SimpleGraph W} (ρ : Perm H.Dart)
    {N : ℕ} (hN : 3 ≤ N) : ∀ p : H.Dart × Fin N, thickNext ρ N (by omega) p ≠ p := by
  rintro ⟨d, ⟨j, hj⟩⟩ h
  have h2 := congrArg (fun q : H.Dart × Fin N ↦ q.2.val) h
  rw [thickNext_apply] at h2
  by_cases hlt : j + 1 < N
  · simp only [hlt, ↓reduceDIte] at h2; omega
  · simp only [hlt, ↓reduceDIte] at h2; omega

private lemma thickNext_sq_ne {W : Type*} {H : SimpleGraph W} (ρ : Perm H.Dart)
    {N : ℕ} (hN : 3 ≤ N) : ∀ p : H.Dart × Fin N,
    thickNext ρ N (by omega) (thickNext ρ N (by omega) p) ≠ p := by
  rintro ⟨d, ⟨j, hj⟩⟩ h
  have h2 := congrArg (fun q : H.Dart × Fin N ↦ q.2.val) h
  rw [thickNext_apply, thickNext_apply] at h2
  by_cases h1 : j + 1 < N
  · simp only [h1, ↓reduceDIte] at h2
    by_cases h3 : j + 1 + 1 < N
    · simp only [h3, ↓reduceDIte] at h2; omega
    · simp only [h3, ↓reduceDIte] at h2; omega
  · simp only [h1, ↓reduceDIte] at h2
    have h0 : (0 : ℕ) + 1 < N := by omega
    simp only [h0, ↓reduceDIte] at h2; omega

private lemma thickNext_pow_lt {W : Type*} {H : SimpleGraph W} (ρ : Perm H.Dart)
    {N : ℕ} (hN : 0 < N) (d : H.Dart) :
    ∀ (m : ℕ) (hm : m < N), (thickNext ρ N hN ^ m) (d, ⟨0, hN⟩) = (d, ⟨m, hm⟩)
  | 0, _ => rfl
  | m + 1, hm => by
    rw [pow_succ', Perm.mul_apply, thickNext_pow_lt ρ hN d m (by omega), thickNext_apply]
    simp only [hm, ↓reduceDIte]

private lemma thickNext_pow_eq {W : Type*} {H : SimpleGraph W} (ρ : Perm H.Dart)
    {N : ℕ} (hN : 0 < N) (d : H.Dart) :
    (thickNext ρ N hN ^ N) (d, ⟨0, hN⟩) = (ρ d, ⟨0, hN⟩) := by
  have h1 : (thickNext ρ N hN ^ ((N - 1) + 1)) (d, ⟨0, hN⟩) = (ρ d, ⟨0, hN⟩) := by
    rw [pow_succ', Perm.mul_apply, thickNext_pow_lt ρ hN d (N - 1) (by omega), thickNext_apply]
    simp only [show ¬ (N - 1 + 1 < N) by omega, ↓reduceDIte]
  simpa [Nat.sub_add_cancel hN] using h1

private lemma thickNext_sameCycle {W : Type*} [Finite W] {H : SimpleGraph W} {ρ : Perm H.Dart}
    (hρ : IsGraphRotation H ρ) {N : ℕ} (hN : 0 < N) (p q : H.Dart × Fin N)
    (hfst : p.1.fst = q.1.fst) : (thickNext ρ N hN).SameCycle p q := by
  have _ : Finite H.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let σ := thickNext ρ N hN
  have h0 : ∀ a : H.Dart × Fin N, σ.SameCycle (a.1, ⟨0, hN⟩) a := fun a ↦
    ⟨(a.2.val : ℤ), by rw [zpow_natCast]; exact thickNext_pow_lt ρ hN a.1 a.2.val a.2.isLt⟩
  have hρ_pow : ∀ m : ℕ, (σ ^ (N * m)) (p.1, ⟨0, hN⟩) = ((ρ ^ m) p.1, ⟨0, hN⟩) := fun m ↦ by
    induction m with
    | zero => rfl
    | succ k ih =>
      rw [Nat.mul_succ, add_comm, pow_add, Perm.mul_apply, ih, thickNext_pow_eq, pow_succ',
        Perm.mul_apply]
  obtain ⟨m, hm⟩ := exists_pow_eq_of_sameCycle ((hρ p.1 q.1).mpr hfst)
  have hmid : σ.SameCycle (p.1, ⟨0, hN⟩) (q.1, ⟨0, hN⟩) :=
    ⟨(N * m : ℤ), by rw [show (N * m : ℤ) = ((N * m : ℕ) : ℤ) by push_cast; rfl,
      zpow_natCast, hρ_pow m, hm]⟩
  exact (h0 p).symm.trans (hmid.trans (h0 q))

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ d : Fin 4, P d
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3

private def thickValid {W : Type*} {H : SimpleGraph W} (N : ℕ)
    (u : (H.Dart × Fin N) × Fin N) (dir : Fin 4) : Prop :=
  ¬ (u.2.val + 1 = N ∧ dir = 2)

private def thickStep {W : Type*} {H : SimpleGraph W} (ρ : Perm H.Dart) (N : ℕ) (hN : 0 < N)
    (u : (H.Dart × Fin N) × Fin N) (dir : Fin 4) : (H.Dart × Fin N) × Fin N :=
  match dir.val with
  | 0 => if h : 0 < u.2.val then (u.1, ⟨u.2.val - 1, by omega⟩)
      else ((u.1.1.symm, u.1.2.rev), u.2)
  | 1 => (thickNext ρ N hN u.1, u.2)
  | 2 => if h : u.2.val + 1 < N then (u.1, ⟨u.2.val + 1, h⟩) else u
  | _ => ((thickNext ρ N hN)⁻¹ u.1, u.2)

private lemma thickStep_zero {W : Type*} {H : SimpleGraph W} (ρ : Perm H.Dart) {N : ℕ}
    (hN : 0 < N) (u : (H.Dart × Fin N) × Fin N) :
    thickStep ρ N hN u 0 = if h : 0 < u.2.val then (u.1, ⟨u.2.val - 1, by omega⟩)
      else ((u.1.1.symm, u.1.2.rev), u.2) := rfl

private lemma thickStep_one {W : Type*} {H : SimpleGraph W} (ρ : Perm H.Dart) {N : ℕ}
    (hN : 0 < N) (u : (H.Dart × Fin N) × Fin N) :
    thickStep ρ N hN u 1 = (thickNext ρ N hN u.1, u.2) := rfl

private lemma thickStep_two {W : Type*} {H : SimpleGraph W} (ρ : Perm H.Dart) {N : ℕ}
    (hN : 0 < N) (u : (H.Dart × Fin N) × Fin N) :
    thickStep ρ N hN u 2 = if h : u.2.val + 1 < N then (u.1, ⟨u.2.val + 1, h⟩) else u := rfl

private lemma thickStep_three {W : Type*} {H : SimpleGraph W} (ρ : Perm H.Dart) {N : ℕ}
    (hN : 0 < N) (u : (H.Dart × Fin N) × Fin N) :
    thickStep ρ N hN u 3 = ((thickNext ρ N hN)⁻¹ u.1, u.2) := rfl

private def thickOpp {W : Type*} {H : SimpleGraph W} (N : ℕ)
    (u : (H.Dart × Fin N) × Fin N) (dir : Fin 4) : Fin 4 :=
  match dir.val with
  | 0 => if 0 < u.2.val then 2 else 0
  | 1 => 3
  | 2 => 0
  | _ => 1

private lemma thickOpp_zero {W : Type*} {H : SimpleGraph W} (N : ℕ)
    (u : (H.Dart × Fin N) × Fin N) :
    thickOpp N u 0 = if 0 < u.2.val then 2 else 0 := rfl

private lemma thickOpp_one {W : Type*} {H : SimpleGraph W} (N : ℕ)
    (u : (H.Dart × Fin N) × Fin N) : thickOpp N u 1 = 3 := rfl

private lemma thickOpp_two {W : Type*} {H : SimpleGraph W} (N : ℕ)
    (u : (H.Dart × Fin N) × Fin N) : thickOpp N u 2 = 0 := rfl

private lemma thickOpp_three {W : Type*} {H : SimpleGraph W} (N : ℕ)
    (u : (H.Dart × Fin N) × Fin N) : thickOpp N u 3 = 1 := rfl

private lemma thickValid_step_opp {W : Type*} {H : SimpleGraph W} (ρ : Perm H.Dart)
    {N : ℕ} (hN : 0 < N) {u : (H.Dart × Fin N) × Fin N} {dir : Fin 4}
    (_hv : thickValid N u dir) :
    thickValid N (thickStep ρ N hN u dir) (thickOpp N u dir) := by
  rcases u with ⟨p, ⟨r, hr⟩⟩
  induction dir using fin4_cases
  · rw [thickStep_zero, thickOpp_zero]
    by_cases h : 0 < r
    · simp only [h, ↓reduceDIte, ↓reduceIte, thickValid]; intro ⟨h1, _⟩; omega
    · simp only [h, ↓reduceDIte, ↓reduceIte, thickValid]; intro ⟨_, h2⟩; simp at h2
  · rw [thickOpp_one]; intro ⟨_, h2⟩; simp at h2
  · rw [thickOpp_two]; intro ⟨_, h2⟩; simp at h2
  · rw [thickOpp_three]; intro ⟨_, h2⟩; simp at h2

private lemma thickStep_step_opp {W : Type*} {H : SimpleGraph W} (ρ : Perm H.Dart)
    {N : ℕ} (hN : 0 < N) {u : (H.Dart × Fin N) × Fin N} {dir : Fin 4}
    (hv : thickValid N u dir) :
    thickStep ρ N hN (thickStep ρ N hN u dir) (thickOpp N u dir) = u := by
  rcases u with ⟨p, ⟨r, hr⟩⟩
  induction dir using fin4_cases
  · rw [thickStep_zero, thickOpp_zero]
    by_cases h : 0 < r
    · simp only [h, ↓reduceDIte, ↓reduceIte, thickStep_two]
      have h1 : r - 1 + 1 < N := by omega
      simp only [h1, ↓reduceDIte]; exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
    · simp only [h, ↓reduceDIte, ↓reduceIte, thickStep_zero, Dart.symm_symm, Fin.rev_rev]
  · rw [thickStep_one, thickOpp_one, thickStep_three]
    exact Prod.ext (Equiv.symm_apply_apply (thickNext ρ N hN) p) rfl
  · have hlt : r + 1 < N := by have : r + 1 ≠ N := fun h ↦ hv ⟨h, rfl⟩; omega
    rw [thickStep_two, thickOpp_two, thickStep_zero]
    simp only [hlt, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_sub_cancel]
  · rw [thickStep_three, thickOpp_three, thickStep_one]
    exact Prod.ext (Equiv.apply_symm_apply (thickNext ρ N hN) p) rfl

private lemma thickOpp_step_opp {W : Type*} {H : SimpleGraph W} (ρ : Perm H.Dart)
    {N : ℕ} (hN : 0 < N) {u : (H.Dart × Fin N) × Fin N} {dir : Fin 4}
    (hv : thickValid N u dir) :
    thickOpp N (thickStep ρ N hN u dir) (thickOpp N u dir) = dir := by
  rcases u with ⟨p, ⟨r, hr⟩⟩
  induction dir using fin4_cases
  · rw [thickStep_zero, thickOpp_zero]
    by_cases h : 0 < r
    · simp only [h, ↓reduceDIte, ↓reduceIte, thickOpp_two]
    · simp only [h, ↓reduceDIte, ↓reduceIte, thickOpp_zero]
  · rfl
  · have hlt : r + 1 < N := by have : r + 1 ≠ N := fun h ↦ hv ⟨h, rfl⟩; omega
    rw [thickStep_two, thickOpp_two, thickOpp_zero]
    simp only [hlt, Nat.zero_lt_succ, ↓reduceDIte, ↓reduceIte]
  · rfl

private lemma thickStep_ne {W : Type*} {H : SimpleGraph W} (ρ : Perm H.Dart)
    {N : ℕ} (hN : 3 ≤ N) {u : (H.Dart × Fin N) × Fin N} {dir : Fin 4}
    (hv : thickValid N u dir) :
    thickStep ρ N (by omega) u dir ≠ u := by
  rcases u with ⟨p, ⟨r, hr⟩⟩
  induction dir using fin4_cases
  · rw [thickStep_zero]
    by_cases h : 0 < r
    · simp only [h, ↓reduceDIte]
      intro heq; have h2 := congrArg (fun v : (H.Dart × Fin N) × Fin N ↦ v.2.val) heq
      dsimp only at h2; omega
    · simp only [h, ↓reduceDIte]
      intro heq; exact Dart.symm_ne p.1 (congrArg (fun v : (H.Dart × Fin N) × Fin N ↦ v.1.1) heq)
  · rw [thickStep_one]; intro heq; exact thickNext_ne ρ hN p (congrArg Prod.fst heq)
  · have hlt : r + 1 < N := by have : r + 1 ≠ N := fun h ↦ hv ⟨h, rfl⟩; omega
    rw [thickStep_two]; simp only [hlt, ↓reduceDIte]
    intro heq; have h2 := congrArg (fun v : (H.Dart × Fin N) × Fin N ↦ v.2.val) heq
    dsimp only at h2; omega
  · rw [thickStep_three]; intro heq
    have h1 := congrArg (thickNext ρ N (by omega)) (congrArg Prod.fst heq)
    simp only [Perm.coe_inv, Equiv.apply_symm_apply] at h1
    exact thickNext_ne ρ hN p h1.symm

private lemma thickStep_inj {W : Type*} {H : SimpleGraph W} {ρ : Perm H.Dart}
    (hρ : IsGraphRotation H ρ) {N : ℕ} (hN : 3 ≤ N) {u : (H.Dart × Fin N) × Fin N}
    {d₁ d₂ : Fin 4} (hv₁ : thickValid N u d₁) (hv₂ : thickValid N u d₂)
    (heq : thickStep ρ N (by omega) u d₁ = thickStep ρ N (by omega) u d₂) : d₁ = d₂ := by
  rcases u with ⟨p, ⟨r, hr⟩⟩
  have hσ_inv_fst : ((thickNext ρ N (by omega))⁻¹ p).1.fst = p.1.fst := by
    have h := thickNext_fst hρ (by omega) ((thickNext ρ N (by omega))⁻¹ p)
    simp only [Perm.coe_inv, Equiv.apply_symm_apply] at h; exact h.symm
  have h1 := congrArg (fun v : (H.Dart × Fin N) × Fin N ↦ v.2.val) heq
  have h2 := congrArg (fun v : (H.Dart × Fin N) × Fin N ↦ v.1.1.fst) heq
  induction d₁ using fin4_cases <;> induction d₂ using fin4_cases
  · rfl
  · rw [thickStep_zero, thickStep_one] at h1 h2
    by_cases h : 0 < r
    · simp only [h, ↓reduceDIte] at h1; omega
    · simp only [h, ↓reduceDIte] at h2; rw [thickNext_fst hρ] at h2
      exact (p.1.fst_ne_snd h2.symm).elim
  · have hlt : r + 1 < N := by have : r + 1 ≠ N := fun h ↦ hv₂ ⟨h, rfl⟩; omega
    rw [thickStep_zero, thickStep_two] at h1; simp only [hlt, ↓reduceDIte] at h1
    by_cases h : 0 < r
    · simp only [h, ↓reduceDIte] at h1; omega
    · simp only [h, ↓reduceDIte] at h1; omega
  · rw [thickStep_zero, thickStep_three] at h1 h2
    by_cases h : 0 < r
    · simp only [h, ↓reduceDIte] at h1; omega
    · simp only [h, ↓reduceDIte] at h2; rw [hσ_inv_fst] at h2
      exact (p.1.fst_ne_snd h2.symm).elim
  · rw [thickStep_one, thickStep_zero] at h1 h2
    by_cases h : 0 < r
    · simp only [h, ↓reduceDIte] at h1; omega
    · simp only [h, ↓reduceDIte] at h2; rw [thickNext_fst hρ] at h2
      exact (p.1.fst_ne_snd h2).elim
  · rfl
  · have hlt : r + 1 < N := by have : r + 1 ≠ N := fun h ↦ hv₂ ⟨h, rfl⟩; omega
    rw [thickStep_one, thickStep_two] at h1; simp only [hlt, ↓reduceDIte] at h1; omega
  · rw [thickStep_one, thickStep_three] at heq
    have hp := congrArg (thickNext ρ N (by omega)) (congrArg Prod.fst heq)
    simp only [Perm.coe_inv, Equiv.apply_symm_apply] at hp
    exact (thickNext_sq_ne ρ hN p hp).elim
  · have hlt : r + 1 < N := by have : r + 1 ≠ N := fun h ↦ hv₁ ⟨h, rfl⟩; omega
    rw [thickStep_two, thickStep_zero] at h1; simp only [hlt, ↓reduceDIte] at h1
    by_cases h : 0 < r
    · simp only [h, ↓reduceDIte] at h1; omega
    · simp only [h, ↓reduceDIte] at h1; omega
  · have hlt : r + 1 < N := by have : r + 1 ≠ N := fun h ↦ hv₁ ⟨h, rfl⟩; omega
    rw [thickStep_two, thickStep_one] at h1; simp only [hlt, ↓reduceDIte] at h1; omega
  · rfl
  · have hlt : r + 1 < N := by have : r + 1 ≠ N := fun h ↦ hv₁ ⟨h, rfl⟩; omega
    rw [thickStep_two, thickStep_three] at h1; simp only [hlt, ↓reduceDIte] at h1; omega
  · rw [thickStep_three, thickStep_zero] at h1 h2
    by_cases h : 0 < r
    · simp only [h, ↓reduceDIte] at h1; omega
    · simp only [h, ↓reduceDIte] at h2; rw [hσ_inv_fst] at h2
      exact (p.1.fst_ne_snd h2).elim
  · rw [thickStep_three, thickStep_one] at heq
    have hp := congrArg (thickNext ρ N (by omega)) (congrArg Prod.fst heq)
    simp only [Perm.coe_inv, Equiv.apply_symm_apply] at hp
    exact (thickNext_sq_ne ρ hN p hp.symm).elim
  · have hlt : r + 1 < N := by have : r + 1 ≠ N := fun h ↦ hv₂ ⟨h, rfl⟩; omega
    rw [thickStep_three, thickStep_two] at h1; simp only [hlt, ↓reduceDIte] at h1; omega
  · rfl

private def thickGraph {W : Type*} (H : SimpleGraph W) (ρ : Perm H.Dart) (N : ℕ) (hN : 3 ≤ N) :
    SimpleGraph ((H.Dart × Fin N) × Fin N) where
  Adj u v := ∃ dir : Fin 4, thickValid N u dir ∧ thickStep ρ N (by omega) u dir = v
  symm := ⟨fun _ _ ⟨dir, hv, heq⟩ ↦
    ⟨thickOpp N _ dir, heq ▸ thickValid_step_opp ρ (by omega) hv,
      heq ▸ thickStep_step_opp ρ (by omega) hv⟩⟩
  loopless := ⟨fun _ ⟨_, hv, heq⟩ ↦ thickStep_ne ρ hN hv heq⟩

private lemma thickGraph_graphGenus_le {W : Type*} [Finite W] {H : SimpleGraph W}
    [Finite H.Dart] {ρ : Perm H.Dart} (hρ : IsGraphRotation H ρ) (N : ℕ) (hN : 3 ≤ N) :
    (thickGraph H ρ N hN).graphGenus ≤ rotationGenus H ρ := by
  classical
  have hN0 : 0 < N := by omega
  let G := thickGraph H ρ N hN
  let TV := (H.Dart × Fin N) × Fin N
  have _ : Finite G.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  let _ : Fintype H.Dart := Fintype.ofFinite H.Dart
  let _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  let TDart := {x : TV × Fin 4 // thickValid N x.1 x.2}
  let _ : Fintype TDart := Fintype.ofFinite TDart
  let eDart : TDart ≃ G.Dart :=
    { toFun := fun x ↦ ⟨(x.val.1, thickStep ρ N hN0 x.val.1 x.val.2), ⟨x.val.2, x.property, rfl⟩⟩
      invFun := fun d ↦ ⟨(d.fst, d.adj.choose), d.adj.choose_spec.1⟩
      left_inv := fun x ↦ by
        let h : G.Adj x.val.1 (thickStep ρ N hN0 x.val.1 x.val.2) := ⟨x.val.2, x.property, rfl⟩
        exact Subtype.ext (Prod.ext rfl
            (thickStep_inj hρ hN h.choose_spec.1 x.property h.choose_spec.2))
      right_inv := fun d ↦ Dart.ext _ _ (Prod.ext rfl d.adj.choose_spec.2) }
  let αG : Perm TDart :=
    { toFun := fun x ↦ ⟨(thickStep ρ N hN0 x.val.1 x.val.2, thickOpp N x.val.1 x.val.2),
        thickValid_step_opp ρ hN0 x.property⟩
      invFun := fun x ↦ ⟨(thickStep ρ N hN0 x.val.1 x.val.2, thickOpp N x.val.1 x.val.2),
        thickValid_step_opp ρ hN0 x.property⟩
      left_inv := fun x ↦ Subtype.ext (Prod.ext (thickStep_step_opp ρ hN0 x.property)
        (thickOpp_step_opp ρ hN0 x.property))
      right_inv := fun x ↦ Subtype.ext (Prod.ext (thickStep_step_opp ρ hN0 x.property)
        (thickOpp_step_opp ρ hN0 x.property)) }
  have hsymm : eDart.permCongr αG = dartSymmPerm G :=
    Equiv.ext fun d ↦ Dart.ext _ _ (Prod.ext d.adj.choose_spec.2
      (thickStep_step_opp ρ hN0 d.adj.choose_spec.1))
  let nextDir (u : TV) (dir : Fin 4) : Fin 4 :=
    match dir.val with
    | 0 => 1 | 1 => if u.2.val + 1 < N then 2 else 3 | 2 => 3 | _ => 0
  let prevDir (u : TV) (dir : Fin 4) : Fin 4 :=
    match dir.val with
    | 0 => 3 | 1 => 0 | 2 => 1 | _ => if u.2.val + 1 < N then 2 else 1
  let ρG : Perm TDart :=
    { toFun := fun x ↦ ⟨(x.val.1, nextDir x.val.1 x.val.2), by
        rcases x with ⟨⟨⟨p, ⟨r, hr⟩⟩, ⟨_ | _ | _ | _ | k, hk⟩⟩, hv⟩
        · intro ⟨_, h2⟩; simp [nextDir] at h2
        · dsimp [thickValid, nextDir]; split_ifs with h
          · intro ⟨h1, _⟩; omega
          · intro ⟨_, h2⟩; simp at h2
        · intro ⟨_, h2⟩; simp [nextDir] at h2
        · intro ⟨_, h2⟩; simp [nextDir] at h2
        · omega⟩
      invFun := fun x ↦ ⟨(x.val.1, prevDir x.val.1 x.val.2), by
        rcases x with ⟨⟨⟨p, ⟨r, hr⟩⟩, ⟨_ | _ | _ | _ | k, hk⟩⟩, hv⟩
        · intro ⟨_, h2⟩; simp [prevDir] at h2
        · intro ⟨_, h2⟩; simp [prevDir] at h2
        · intro ⟨_, h2⟩; simp [prevDir] at h2
        · dsimp [thickValid, prevDir]; split_ifs with h
          · intro ⟨h1, _⟩; omega
          · intro ⟨_, h2⟩; simp at h2
        · omega⟩
      left_inv := by
        rintro ⟨⟨⟨p, ⟨r, hr⟩⟩, dir⟩, hv⟩
        induction dir using fin4_cases
        · exact Subtype.ext (Prod.ext rfl rfl)
        · exact Subtype.ext (Prod.ext rfl (by dsimp [nextDir, prevDir]; split_ifs <;> rfl))
        · have hlt : r + 1 < N := by have : r + 1 ≠ N := fun h' ↦ hv ⟨h', rfl⟩; omega
          exact Subtype.ext (Prod.ext rfl (by
            change prevDir (p, ⟨r, hr⟩) 3 = 2; simp [prevDir, hlt]))
        · exact Subtype.ext (Prod.ext rfl rfl)
      right_inv := by
        rintro ⟨⟨⟨p, ⟨r, hr⟩⟩, dir⟩, hv⟩
        induction dir using fin4_cases
        · exact Subtype.ext (Prod.ext rfl rfl)
        · exact Subtype.ext (Prod.ext rfl rfl)
        · have hlt : r + 1 < N := by have : r + 1 ≠ N := fun h' ↦ hv ⟨h', rfl⟩; omega
          exact Subtype.ext (Prod.ext rfl (by
            change nextDir (p, ⟨r, hr⟩) 1 = 2; simp [nextDir, hlt]))
        · exact Subtype.ext (Prod.ext rfl (by dsimp [nextDir, prevDir]; split_ifs <;> rfl)) }
  have hρG_sc : ∀ x y : TDart, ρG.SameCycle x y ↔ x.val.1 = y.val.1 := fun x y ↦ by
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hu ↦ ?_⟩
    · have hinv : ∀ (m : ℤ) (z : TDart), ((ρG ^ m) z).val.1 = z.val.1 := fun m ↦
        Int.induction_on m (fun _ ↦ rfl)
          (fun _ ih z ↦ by rw [zpow_add, zpow_one, Perm.mul_apply, ih]; rfl)
          (fun _ ih z ↦ by rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Perm.mul_apply, ih]; rfl)
      exact (hinv k x).symm.trans (congrArg (fun z : TDart ↦ z.val.1) hk)
    · have h0 : ∀ z : TDart, ρG.SameCycle ⟨(z.val.1, 0), fun h ↦ by simp at h⟩ z := by
        rintro ⟨⟨⟨p, ⟨r, hr⟩⟩, dir⟩, hv⟩
        induction dir using fin4_cases
        · exact SameCycle.refl _ _
        · exact ⟨1, rfl⟩
        · have hlt : r + 1 < N := by have : r + 1 ≠ N := fun h' ↦ hv ⟨h', rfl⟩; omega
          refine ⟨(2 : ℤ), Subtype.ext (Prod.ext rfl ?_)⟩
          change nextDir (p, ⟨r, hr⟩) (nextDir (p, ⟨r, hr⟩) 0) = 2
          simp [nextDir, hlt]
        · by_cases hlt : r + 1 < N
          · refine ⟨(3 : ℤ), Subtype.ext (Prod.ext rfl ?_)⟩
            change nextDir (p, ⟨r, hr⟩) (nextDir (p, ⟨r, hr⟩) (nextDir (p, ⟨r, hr⟩) 0)) = 3
            simp [nextDir, hlt]
          · refine ⟨(2 : ℤ), Subtype.ext (Prod.ext rfl ?_)⟩
            change nextDir (p, ⟨r, hr⟩) (nextDir (p, ⟨r, hr⟩) 0) = 3
            simp [nextDir, hlt]
      exact (h0 x).symm.trans (by rw [hu]; exact h0 y)
  have hrot : IsGraphRotation G (eDart.permCongr ρG) := fun d₁ d₂ ↦ by
    have h1 : (eDart.symm d₁).val.1 = d₁.fst := rfl
    have h2 : (eDart.symm d₂).val.1 = d₂.fst := rfl
    rw [sameCycle_permCongr_iff, hρG_sc, h1, h2]
  refine (graphGenus_le_rotationGenus hrot).trans ?_
  -- 1. Dart count: card TDart + D * N = 4 * D * N * N
  let D := Fintype.card H.Dart
  have hcard_TDart : Fintype.card TDart + D * N = 4 * D * N * N := by
    let eC : TDart ⊕ (H.Dart × Fin N) ≃ TV × Fin 4 :=
      { toFun := Sum.elim Subtype.val (fun p ↦ ((p, ⟨N - 1, by omega⟩), 2))
        invFun := fun z ↦ if h : thickValid N z.1 z.2 then Sum.inl ⟨z, h⟩ else Sum.inr z.1.1
        left_inv := fun w ↦ by
          rcases w with ⟨z, hz⟩ | p
          · simp [hz]
          · have hnv : ¬ thickValid N (p, ⟨N - 1, by omega⟩) 2 := by
              simp [thickValid]; omega
            simp [hnv]
        right_inv := fun z ↦ by
          by_cases h : thickValid N z.1 z.2
          · simp [h]
          · simp only [h, ↓reduceDIte, Sum.elim_inr]
            simp only [thickValid, not_not] at h
            have hlt := z.1.2.isLt
            exact Prod.ext (Prod.ext rfl (Fin.ext (by dsimp only; omega))) h.2.symm }
    have hc := Fintype.card_congr eC
    simp [TV, Fintype.card_sum, Fintype.card_prod] at hc; linarith
  -- 2. Vertex count: D * N * N ≤ orbitCount ρG
  have hV : D * N * N ≤ orbitCount ρG := by
    let proj : Quotient (SameCycle.setoid ρG) → TV :=
      Quotient.lift (fun x ↦ x.val.1) (fun _ _ h ↦ (hρG_sc _ _).mp h)
    have hsurj : Function.Surjective proj := fun u ↦
      ⟨Quotient.mk _ ⟨(u, 0), fun h ↦ by simp at h⟩, rfl⟩
    have hle := Nat.card_le_card_of_surjective proj hsurj
    rw [← orbitCount_def, Nat.card_eq_fintype_card] at hle
    simp only [TV, Fintype.card_prod, Fintype.card_fin] at hle; linarith
  -- 3. Face lower bound via 4-summand faceTag
  let τ : Perm (H.Dart × Fin (N - 1)) :=
    { toFun := fun q ↦ (q.1.symm, q.2.rev)
      invFun := fun q ↦ (q.1.symm, q.2.rev)
      left_inv := fun q ↦ by simp
      right_inv := fun q ↦ by simp }
  have hτ_pm : IsPerfectMatching τ := isPerfectMatching_iff.mpr
    ⟨fun q ↦ by simp [τ], fun q h ↦ Dart.symm_ne q.1 (congrArg Prod.fst h)⟩
  let Face := ((H.Dart × Fin N) × Fin (N - 1)) ⊕ Quotient (SameCycle.setoid ρ) ⊕
    Quotient (SameCycle.setoid τ) ⊕ Quotient (SameCycle.setoid (ρ * dartSymmPerm H))
  let faceTag : TDart → Face := fun ⟨⟨⟨⟨d, j⟩, r⟩, dir⟩, hv⟩ ↦
    if h0 : dir = 0 then
      if h : 0 < r.val then Sum.inl ((d, j), ⟨r.val - 1, by omega⟩)
      else if hj : j.val + 1 < N then
        Sum.inr (Sum.inr (Sum.inl (Quotient.mk _ (d, ⟨j.val, by omega⟩))))
      else Sum.inr (Sum.inr (Sum.inr (Quotient.mk _ d.symm)))
    else if h1 : dir = 1 then
      if h : r.val + 1 < N then Sum.inl ((d, j), ⟨r.val, by omega⟩)
      else Sum.inr (Sum.inl (Quotient.mk _ d))
    else if h2 : dir = 2 then
      Sum.inl ((thickNext ρ N hN0)⁻¹ (d, j), ⟨r.val, by
        have : r.val + 1 ≠ N := fun h ↦ hv ⟨h, h2⟩; omega⟩)
    else
      if h : 0 < r.val then Sum.inl ((thickNext ρ N hN0)⁻¹ (d, j), ⟨r.val - 1, by omega⟩)
      else if hj : 0 < j.val then
        Sum.inr (Sum.inr (Sum.inl (Quotient.mk _ (d, ⟨j.val - 1, by omega⟩))))
      else Sum.inr (Sum.inr (Sum.inr (Quotient.mk _ d)))
  have hface_inv : ∀ x : TDart, faceTag ((αG * ρG) x) = faceTag x := by
    rintro ⟨⟨⟨⟨d, j⟩, ⟨r, hr_lt⟩⟩, dir⟩, hv⟩
    induction dir using fin4_cases
    · have hstep : (αG * ρG) ⟨(((d, j), ⟨r, hr_lt⟩), 0), hv⟩ =
          ⟨(thickStep ρ N hN0 ((d, j), ⟨r, hr_lt⟩) 1, 3), fun h ↦ by simp at h⟩ :=
        Subtype.ext (Prod.ext rfl rfl)
      rw [hstep, thickStep_one]
      by_cases hr : 0 < r
      · simp [faceTag, hr]
      · by_cases hj : j.val + 1 < N
        · simp [faceTag, thickNext, hr, hj]
        · rw [thickNext_apply]; simp only [hj, ↓reduceDIte]
          simp only [faceTag, hr, hj, ↓reduceDIte, show (3 : Fin 4) ≠ 0 by decide,
            show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide, lt_self_iff_false]
          refine congrArg (fun q ↦ Sum.inr (Sum.inr (Sum.inr q))) (Quotient.sound ?_)
          change (ρ * dartSymmPerm H).SameCycle (ρ d) d.symm
          exact ⟨(-1 : ℤ), by simp [Perm.mul_apply]; rfl⟩
    · by_cases hr : r + 1 < N
      · have hstep : (αG * ρG) ⟨(((d, j), ⟨r, hr_lt⟩), 1), hv⟩ =
            ⟨(((d, j), ⟨r + 1, hr⟩), 0), fun h ↦ by simp at h⟩ :=
          Subtype.ext (by simp [αG, ρG, nextDir, hr, thickStep_two, thickOpp_two])
        rw [hstep]; simp [faceTag, hr]
      · have hstep : (αG * ρG) ⟨(((d, j), ⟨r, hr_lt⟩), 1), hv⟩ =
            ⟨(((thickNext ρ N hN0)⁻¹ (d, j), ⟨r, hr_lt⟩), 1), fun h ↦ by simp at h⟩ :=
          Subtype.ext (by simp [αG, ρG, nextDir, hr, thickStep_three, thickOpp_three])
        rw [hstep]
        simp only [faceTag, hr, ↓reduceDIte]
        refine congrArg (fun q ↦ Sum.inr (Sum.inl q)) (Quotient.sound ?_)
        change ρ.SameCycle ((thickNext ρ N hN0)⁻¹ (d, j)).1 d
        dsimp [thickNext]; split_ifs
        · exact SameCycle.refl _ _
        · exact ⟨1, by simp⟩
    · have hr : r + 1 < N := by have : r + 1 ≠ N := fun h ↦ hv ⟨h, rfl⟩; omega
      have hstep : (αG * ρG) ⟨(((d, j), ⟨r, hr_lt⟩), 2), hv⟩ =
          ⟨(((thickNext ρ N hN0)⁻¹ (d, j), ⟨r, hr_lt⟩), 1), fun h ↦ by simp at h⟩ :=
        Subtype.ext (Prod.ext rfl rfl)
      rw [hstep]; simp [faceTag, hr]
    · by_cases hr : 0 < r
      · have hstep : (αG * ρG) ⟨(((d, j), ⟨r, hr_lt⟩), 3), hv⟩ =
            ⟨(((d, j), ⟨r - 1, by omega⟩), 2), fun ⟨h1, _⟩ ↦ by dsimp only at h1; omega⟩ :=
          Subtype.ext (by simp [αG, ρG, nextDir, hr, thickStep_zero, thickOpp_zero])
        rw [hstep]; simp [faceTag, hr]
      · have hstep : (αG * ρG) ⟨(((d, j), ⟨r, hr_lt⟩), 3), hv⟩ =
            ⟨(((d.symm, j.rev), ⟨r, hr_lt⟩), 0), fun h ↦ by simp at h⟩ :=
          Subtype.ext (by simp [αG, ρG, nextDir, hr, thickStep_zero, thickOpp_zero])
        rw [hstep]
        by_cases hj : 0 < j.val
        · have hrev : j.rev.val + 1 < N := by rw [Fin.val_rev]; omega
          simp only [faceTag, hr, hj, hrev, ↓reduceDIte]
          refine congrArg (fun q ↦ Sum.inr (Sum.inr (Sum.inl q))) (Quotient.sound ⟨1, ?_⟩)
          exact Prod.ext rfl (Fin.ext (by simp [τ, Fin.val_rev]; omega))
        · have hj0 : j.val = 0 := by omega
          have hrev : ¬ (j.rev.val + 1 < N) := by rw [Fin.val_rev]; omega
          simp only [faceTag, hr, hj, hrev, ↓reduceDIte, Dart.symm_symm]
          rfl
  have hface_surj : Function.Surjective faceTag := by
    rintro (⟨⟨d, j⟩, r'⟩ | q | q | q)
    · exact ⟨⟨(((d, j), ⟨r'.val, by omega⟩), 1), fun h ↦ by simp at h⟩,
        by simp [faceTag, show r'.val + 1 < N by omega]⟩
    · obtain ⟨d, rfl⟩ := Quotient.exists_rep q
      exact ⟨⟨(((d, ⟨0, hN0⟩), ⟨N - 1, by omega⟩), 1), fun h ↦ by simp at h⟩,
        by simp [faceTag, show ¬ (N - 1 + 1 < N) by omega]⟩
    · obtain ⟨⟨d, j'⟩, rfl⟩ := Quotient.exists_rep q
      exact ⟨⟨(((d, ⟨j'.val, by omega⟩), ⟨0, hN0⟩), 0), fun h ↦ by simp at h⟩,
        by simp [faceTag, show j'.val + 1 < N by omega]⟩
    · obtain ⟨d, rfl⟩ := Quotient.exists_rep q
      exact ⟨⟨(((d, ⟨0, hN0⟩), ⟨0, hN0⟩), 3), fun h ↦ by simp at h⟩, by simp [faceTag]⟩
  have hface_zpow : ∀ (k : ℤ) (x : TDart), faceTag (((αG * ρG) ^ k) x) = faceTag x := fun k ↦
    Int.induction_on k (fun _ ↦ rfl)
      (fun _ ih x ↦ by rw [zpow_add, zpow_one, Perm.mul_apply, ih, hface_inv])
      (fun _ ih x ↦ by
        rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Perm.mul_apply, ih]
        simpa using (hface_inv ((αG * ρG)⁻¹ x)).symm)
  let qFace : Quotient (SameCycle.setoid (αG * ρG)) → Face :=
    Quotient.lift faceTag fun _ _ ⟨k, hk⟩ ↦ (hface_zpow k _).symm.trans (congrArg faceTag hk)
  have hF_le : Nat.card Face ≤ orbitCount (αG * ρG) := by
    rw [orbitCount_def]
    exact Nat.card_le_card_of_surjective qFace fun y ↦
      let ⟨x, hx⟩ := hface_surj y; ⟨Quotient.mk _ x, hx⟩
  have hcard_τ : 2 * orbitCount τ = D * (N - 1) := by
    have h1 := two_mul_involutionEdgeCount_of_isPerfectMatching hτ_pm
    have h2 := involutionEdgeCount_add_orbitCount τ
    simp only [Fintype.card_prod, Fintype.card_fin] at h1 h2; linarith
  have hface_conj : orbitCount (ρ * dartSymmPerm H) = orbitCount (dartSymmPerm H * ρ) := by
    have heq : (dartSymmPerm H).permCongr (ρ * dartSymmPerm H) = dartSymmPerm H * ρ :=
      Equiv.ext fun d ↦ by simp [dartSymmPerm_apply]
    rw [← heq, orbitCount_permCongr]
  have h2F : 2 * D * N * (N - 1) + 2 * orbitCount ρ + D * (N - 1) +
      2 * orbitCount (dartSymmPerm H * ρ) ≤ 2 * orbitCount (αG * ρG) := by
    have hF' : D * N * (N - 1) + orbitCount ρ + orbitCount τ +
        orbitCount (ρ * dartSymmPerm H) ≤ orbitCount (αG * ρG) := by
      have hcardF : Nat.card Face = D * N * (N - 1) + orbitCount ρ + orbitCount τ +
          orbitCount (ρ * dartSymmPerm H) := by
        dsimp only [Face]
        rw [Nat.card_sum, Nat.card_sum, Nat.card_sum, ← orbitCount_def, ← orbitCount_def,
          ← orbitCount_def, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin]
        ring
      omega
    rw [hface_conj] at hF'; linarith
  -- 4. Component upper bound: C_G ≤ C_H
  let HG := Subgroup.closure ({ρG, αG} : Set (Perm TDart))
  let HG' := Subgroup.closure ({eDart.permCongr ρG, dartSymmPerm G} : Set (Perm G.Dart))
  let HH := Subgroup.closure ({ρ, dartSymmPerm H} : Set (Perm H.Dart))
  have hC_eq : Nat.card (orbitRel.Quotient HG' G.Dart) = Nat.card (orbitRel.Quotient HG TDart) := by
    have h1 := orbitRel_closure_le (ρ₁ := ρG) (α₁ := αG)
      (ρ₂ := eDart.permCongr ρG) (α₂ := dartSymmPerm G) eDart
      (fun x ↦ ⟨⟨eDart.permCongr ρG, Subgroup.subset_closure (Set.mem_insert _ _)⟩, by simp⟩)
      (fun x ↦ ⟨⟨dartSymmPerm G, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩, by
        rw [← hsymm]; simp⟩)
    have h2 := orbitRel_closure_le (ρ₁ := eDart.permCongr ρG) (α₁ := dartSymmPerm G)
      (ρ₂ := ρG) (α₂ := αG) eDart.symm
      (fun y ↦ ⟨⟨ρG, Subgroup.subset_closure (Set.mem_insert _ _)⟩, by simp⟩)
      (fun y ↦ ⟨⟨αG, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩, by
        rw [← hsymm]; simp⟩)
    let φ : orbitRel.Quotient HG TDart ≃ orbitRel.Quotient HG' G.Dart :=
      { toFun := Quotient.lift (fun x ↦ Quotient.mk'' (eDart x)) fun _ _ ⟨⟨g, hg⟩, h⟩ ↦
          Quotient.sound (h ▸ h1 g hg _)
        invFun := Quotient.lift (fun y ↦ Quotient.mk'' (eDart.symm y)) fun _ _ ⟨⟨g, hg⟩, h⟩ ↦
          Quotient.sound (h ▸ h2 g hg _)
        left_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ by simp
        right_inv := fun q ↦ Quotient.inductionOn q fun _ ↦ by simp }
    exact Nat.card_congr φ.symm
  have hrel_u : ∀ x y : TDart, x.val.1 = y.val.1 → orbitRel HG TDart x y := fun x y hu ↦ by
    obtain ⟨k, hk⟩ := (hρG_sc y x).mpr hu.symm
    exact ⟨⟨ρG ^ k, zpow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) k⟩, hk⟩
  have hrel_step : ∀ (u : TV) (dir : Fin 4) (hv : thickValid N u dir),
      orbitRel HG TDart ⟨(thickStep ρ N hN0 u dir, 0), fun h ↦ by simp at h⟩
        ⟨(u, 0), fun h ↦ by simp at h⟩ := fun u dir hv ↦
    (orbitRel HG TDart).trans (hrel_u _ (αG ⟨(u, dir), hv⟩) rfl)
      ((orbitRel HG TDart).trans ⟨⟨αG, Subgroup.subset_closure (Set.mem_insert_of_mem _ rfl)⟩, rfl⟩
        (hrel_u ⟨(u, dir), hv⟩ _ rfl))
  have hrel_σ : ∀ (m : ℕ) (p : H.Dart × Fin N),
      orbitRel HG TDart ⟨(((thickNext ρ N hN0 ^ m) p, ⟨0, hN0⟩), 0), fun h ↦ by simp at h⟩
        ⟨((p, ⟨0, hN0⟩), 0), fun h ↦ by simp at h⟩ := fun m p ↦ by
    induction m with
    | zero => exact ⟨1, rfl⟩
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply]
      exact (orbitRel HG TDart).trans
        (hrel_step (((thickNext ρ N hN0 ^ k) p, ⟨0, hN0⟩)) 1 (fun h ↦ by simp at h)) ih
  have hrel_r : ∀ (r : ℕ) (hr : r < N) (p : H.Dart × Fin N),
      orbitRel HG TDart ⟨((p, ⟨r, hr⟩), 0), fun h ↦ by simp at h⟩
        ⟨((p, ⟨0, hN0⟩), 0), fun h ↦ by simp at h⟩ := fun r hr p ↦ by
    induction r with
    | zero => exact ⟨1, rfl⟩
    | succ k ih =>
      have hst := hrel_step (p, ⟨k, by omega⟩) 2 (fun ⟨h1, _⟩ ↦ by dsimp only at h1; omega)
      simp only [thickStep_two, show k + 1 < N by omega, ↓reduceDIte] at hst
      exact (orbitRel HG TDart).trans hst (ih (by omega))
  let fC : H.Dart → TDart := fun d ↦ ⟨(((d, ⟨0, hN0⟩), ⟨0, hN0⟩), 0), fun h ↦ by simp at h⟩
  have hfC_le := orbitRel_closure_le (ρ₁ := ρ) (α₁ := dartSymmPerm H) (ρ₂ := ρG) (α₂ := αG) fC
    (fun d ↦ by
      have h := hrel_σ N (d, ⟨0, hN0⟩); rwa [thickNext_pow_eq] at h)
    (fun d ↦ by
      have h1 := hrel_step ((d, ⟨0, hN0⟩), ⟨0, hN0⟩) 0 (fun h ↦ by simp at h)
      simp only [thickStep, lt_self_iff_false, ↓reduceDIte] at h1
      have h2 := hrel_σ (N - 1) (d.symm, ⟨0, hN0⟩)
      rw [thickNext_pow_lt ρ hN0 d.symm (N - 1) (by omega),
        show (⟨N - 1, by omega⟩ : Fin N) = (⟨0, hN0⟩ : Fin N).rev by
          exact Fin.ext (by simp [Fin.val_rev])] at h2
      exact (orbitRel HG TDart).trans ((orbitRel HG TDart).symm h2) h1)
  let qC : orbitRel.Quotient HH H.Dart → orbitRel.Quotient HG TDart :=
    Quotient.lift (fun d ↦ Quotient.mk'' (fC d)) fun _ _ ⟨⟨g, hg⟩, h⟩ ↦
      Quotient.sound (h ▸ hfC_le g hg _)
  have hC : Nat.card (orbitRel.Quotient HG TDart) ≤ Nat.card (orbitRel.Quotient HH H.Dart) :=
    Nat.card_le_card_of_surjective qC fun q ↦ Quotient.inductionOn q fun ⟨⟨⟨⟨d, j⟩, r⟩, dir⟩, hv⟩ ↦
      ⟨Quotient.mk'' d, Quotient.sound ((orbitRel HG TDart).symm (by
        have h1 := hrel_u ⟨(((d, j), r), dir), hv⟩ ⟨(((d, j), r), 0), fun h ↦ by simp at h⟩ rfl
        have h2 := hrel_r r.val r.isLt (d, j)
        have h3 := hrel_σ j.val (d, ⟨0, hN0⟩)
        rw [thickNext_pow_lt ρ hN0 d j.val j.isLt] at h3
        exact (orbitRel HG TDart).trans h1 ((orbitRel HG TDart).trans h2 h3)))⟩
  -- 5. Euler characteristic inequality
  have hαG_pm : IsPerfectMatching αG := isPerfectMatching_iff.mpr
    ⟨fun x ↦ Subtype.ext (Prod.ext (thickStep_step_opp ρ hN0 x.property)
        (thickOpp_step_opp ρ hN0 x.property)),
      fun x h ↦ thickStep_ne ρ hN x.property (congrArg (fun z : TDart ↦ z.val.1) h)⟩
  have hEG := two_mul_involutionEdgeCount_of_isPerfectMatching hαG_pm
  have hEH := two_mul_involutionEdgeCount_of_isPerfectMatching (isPerfectMatching_dartSymmPerm H)
  have hχ : dartEulerChar ρ (dartSymmPerm H) ≤ dartEulerChar ρG αG := by
    rw [dartEulerChar_def, dartEulerChar_def]
    have hN1 : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
    have hcardZ : (Fintype.card TDart : ℤ) + (D : ℤ) * N = 4 * D * N * N := by
      exact_mod_cast hcard_TDart
    have h2EZ : 2 * (involutionEdgeCount αG : ℤ) = Fintype.card TDart := by exact_mod_cast hEG
    have h2EHZ : 2 * (involutionEdgeCount (dartSymmPerm H) : ℤ) = D := by exact_mod_cast hEH
    have hVZ : (D : ℤ) * N * N ≤ orbitCount ρG := by exact_mod_cast hV
    have h2FZ : 2 * (D : ℤ) * N * ((N - 1 : ℕ) : ℤ) + 2 * orbitCount ρ +
        (D : ℤ) * ((N - 1 : ℕ) : ℤ) + 2 * orbitCount (dartSymmPerm H * ρ) ≤
        2 * orbitCount (αG * ρG) := by exact_mod_cast h2F
    have hmul : 2 * (D : ℤ) * N * N - (4 * D * N * N - D * N) +
        2 * D * N * ((N - 1 : ℕ) : ℤ) + D * ((N - 1 : ℕ) : ℤ) = -(D : ℤ) := by
      rw [hN1]; ring
    linarith
  have hχ_eq : dartEulerChar (eDart.permCongr ρG) (dartSymmPerm G) = dartEulerChar ρG αG := by
    rw [← hsymm, dartEulerChar_permCongr]
  have hG2 := two_mul_rotationGenus G (eDart.permCongr ρG)
  have hH2 := two_mul_rotationGenus H ρ
  rw [hχ_eq, hC_eq] at hG2
  have hCZ : (Nat.card (orbitRel.Quotient HG TDart) : ℤ) ≤
      Nat.card (orbitRel.Quotient HH H.Dart) := by exact_mod_cast hC
  linarith

private lemma exists_thickening_minor_survival {W : Type*} [Finite W] (H : SimpleGraph W)
    {ρ : Perm H.Dart} (hρ : IsGraphRotation H ρ) (M : ℕ) :
    let W_iso := {w : W // ¬ ∃ u, H.Adj w u}
    let N := 2 * M + 3
    let G := (⊥ : SimpleGraph (W_iso × Fin (M + 1))) ⊕g thickGraph H ρ N (by omega)
    ∀ X : Set (W_iso × Fin (M + 1) ⊕ (H.Dart × Fin N) × Fin N),
      X.ncard ≤ M → IsMinor H (G.induce Xᶜ) := by
  classical
  intro W_iso N G X hX
  have hN0 : 0 < N := by omega
  have _ : Finite H.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have hfinX : X.Finite := Set.toFinite X
  have _ : Finite X := hfinX.to_subtype
  have hr₀_ex : ∃ r₀ : Fin N, ∀ p : H.Dart × Fin N, Sum.inr (p, r₀) ∉ X := by
    let S : Set (Fin N) := {r : Fin N | ∃ p : H.Dart × Fin N, Sum.inr (p, r) ∈ X}
    have hle : S.ncard ≤ X.ncard := by
      let f : {x // x ∈ X} → Option (Fin N) := fun x ↦
        match x.val with | Sum.inr v => some v.2 | Sum.inl _ => none
      have hsub : some '' S ⊆ Set.range f := by
        rintro _ ⟨r, ⟨p, hp⟩, rfl⟩; exact ⟨⟨Sum.inr (p, r), hp⟩, rfl⟩
      calc S.ncard = (some '' S).ncard :=
            (Set.ncard_image_of_injective S (Option.some_injective _)).symm
        _ ≤ (Set.range f).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ Nat.card {x // x ∈ X} := by
          rw [← Set.image_univ]
          exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp [Set.ncard_univ])
        _ = X.ncard := Nat.card_coe_set_eq X
    have hlt : S.ncard < (Set.univ : Set (Fin N)).ncard := by
      rw [Set.ncard_univ, Nat.card_fin]; omega
    obtain ⟨r₀, _, hr₀⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt (Set.toFinite _)
    exact ⟨r₀, fun p hp ↦ hr₀ ⟨p, hp⟩⟩
  obtain ⟨r₀, hr₀⟩ := hr₀_ex
  have hj₀_ex : ∃ j₀ : Fin N, ∀ (d : H.Dart) (r : Fin N),
      Sum.inr ((d, j₀), r) ∉ X ∧ Sum.inr ((d, j₀.rev), r) ∉ X := by
    let S₁ : Set (Fin N) := {j : Fin N | ∃ d r, Sum.inr ((d, j), r) ∈ X}
    let S₂ : Set (Fin N) := Fin.rev '' S₁
    have hle₁ : S₁.ncard ≤ X.ncard := by
      let f : {x // x ∈ X} → Option (Fin N) := fun x ↦
        match x.val with | Sum.inr v => some v.1.2 | Sum.inl _ => none
      have hsub : some '' S₁ ⊆ Set.range f := by
        rintro _ ⟨j, ⟨d, r, hp⟩, rfl⟩; exact ⟨⟨Sum.inr ((d, j), r), hp⟩, rfl⟩
      calc S₁.ncard = (some '' S₁).ncard :=
            (Set.ncard_image_of_injective S₁ (Option.some_injective _)).symm
        _ ≤ (Set.range f).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ Nat.card {x // x ∈ X} := by
          rw [← Set.image_univ]
          exact (Set.ncard_image_le (Set.toFinite _)).trans (by simp [Set.ncard_univ])
        _ = X.ncard := Nat.card_coe_set_eq X
    have hle₂ : S₂.ncard ≤ S₁.ncard := Set.ncard_image_le (Set.toFinite _)
    have hlt : (S₁ ∪ S₂).ncard < (Set.univ : Set (Fin N)).ncard := by
      have hu := Set.ncard_union_le S₁ S₂
      rw [Set.ncard_univ, Nat.card_fin]; omega
    obtain ⟨j₀, _, hj₀⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt (Set.toFinite _)
    exact ⟨j₀, fun d r ↦ ⟨fun h ↦ hj₀ (Or.inl ⟨d, r, h⟩),
      fun h ↦ hj₀ (Or.inr ⟨j₀.rev, ⟨d, r, h⟩, Fin.rev_rev j₀⟩)⟩⟩
  obtain ⟨j₀, hj₀⟩ := hj₀_ex
  have hiso_ex : ∀ w : W_iso, ∃ i : Fin (M + 1), Sum.inl (w, i) ∉ X := fun w ↦ by
    let S : Set (Fin (M + 1)) := {i | Sum.inl (w, i) ∈ X}
    have hle : S.ncard ≤ X.ncard := by
      have hinj : Function.Injective (fun i : Fin (M + 1) ↦ (Sum.inl (w, i) :
          W_iso × Fin (M + 1) ⊕ (H.Dart × Fin N) × Fin N)) :=
        fun _ _ h ↦ (Prod.mk.inj (Sum.inl.inj h)).2
      rw [← Set.ncard_image_of_injective S hinj]
      exact Set.ncard_le_ncard (fun _ ⟨i, hi, heq⟩ ↦ heq ▸ hi) hfinX
    have hlt : S.ncard < (Set.univ : Set (Fin (M + 1))).ncard := by
      rw [Set.ncard_univ, Nat.card_fin]; omega
    obtain ⟨i, _, hi⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard hlt (Set.toFinite _)
    exact ⟨i, hi⟩
  let Vc := {v : W_iso × Fin (M + 1) ⊕ (H.Dart × Fin N) × Fin N // v ∈ Xᶜ}
  let B : W → Set Vc := fun w ↦
    if h : ∃ u, H.Adj w u then
      {v : Vc | ∃ (d : H.Dart) (j r : Fin N), v.val = Sum.inr ((d, j), r) ∧ d.fst = w ∧
        (r = r₀ ∨ ((j = j₀ ∨ j = j₀.rev) ∧ r.val ≤ r₀.val))}
    else {⟨Sum.inl (⟨w, h⟩, (hiso_ex ⟨w, h⟩).choose), (hiso_ex ⟨w, h⟩).choose_spec⟩}
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro w
    by_cases hw : ∃ u, H.Adj w u
    · obtain ⟨u₀, hu₀⟩ := hw
      let d₀ : H.Dart := ⟨(w, u₀), hu₀⟩
      refine ⟨⟨Sum.inr ((d₀, j₀), r₀), hr₀ _⟩, ?_⟩
      simp only [B, show ∃ u, H.Adj w u from ⟨u₀, hu₀⟩, ↓reduceDIte]
      exact ⟨d₀, j₀, r₀, rfl, rfl, Or.inl rfl⟩
    · refine ⟨⟨Sum.inl (⟨w, hw⟩, (hiso_ex ⟨w, hw⟩).choose), (hiso_ex ⟨w, hw⟩).choose_spec⟩, ?_⟩
      simp [B, hw]
  · intro w
    by_cases hw : ∃ u, H.Adj w u
    · obtain ⟨u₀, hu₀⟩ := hw
      let d₀ : H.Dart := ⟨(w, u₀), hu₀⟩
      let mkRing : ∀ (p : H.Dart × Fin N), p.1.fst = w → B w := fun p hp ↦
        ⟨⟨Sum.inr (p, r₀), hr₀ _⟩, by
          simp only [B, show ∃ u, H.Adj w u from ⟨u₀, hu₀⟩, ↓reduceDIte]
          exact ⟨p.1, p.2, r₀, rfl, hp, Or.inl rfl⟩⟩
      let base : B w := mkRing (d₀, j₀) rfl
      have _ : Nonempty (B w) := ⟨base⟩
      have hring : ∀ (p : H.Dart × Fin N) (hp : p.1.fst = w),
          ((G.induce Xᶜ).induce (B w)).Reachable (mkRing p hp) base := fun p hp ↦ by
        obtain ⟨m, hm⟩ := exists_pow_eq_of_sameCycle (thickNext_sameCycle hρ hN0 p (d₀, j₀) hp)
        have hfk_of : ∀ (k : ℕ) (q : H.Dart × Fin N), q.1.fst = w →
            ((thickNext ρ N hN0 ^ k) q).1.fst = w := fun k q hq ↦ by
          induction k with
          | zero => exact hq
          | succ n ihn => rw [pow_succ', Perm.mul_apply, thickNext_fst hρ]; exact ihn
        have hwalk : ∀ (k : ℕ) (q : H.Dart × Fin N) (hq : q.1.fst = w),
            ((G.induce Xᶜ).induce (B w)).Reachable (mkRing q hq)
              (mkRing ((thickNext ρ N hN0 ^ k) q) (hfk_of k q hq)) := fun k ↦ by
          induction k with
          | zero => intro _ _; exact Reachable.refl _
          | succ n ihn =>
            intro q hq
            have hq' : (thickNext ρ N hN0 q).1.fst = w := (thickNext_fst hρ hN0 q).trans hq
            have hstep : ((G.induce Xᶜ).induce (B w)).Adj (mkRing q hq)
                (mkRing (thickNext ρ N hN0 q) hq') :=
              show G.Adj (Sum.inr (q, r₀)) (Sum.inr (thickNext ρ N hN0 q, r₀)) from
                sum_adj_inr.mpr ⟨1, fun h ↦ by simp at h, rfl⟩
            exact hstep.reachable.trans (by
              simpa [pow_succ, Perm.mul_apply] using ihn (thickNext ρ N hN0 q) hq')
        have heq : mkRing ((thickNext ρ N hN0 ^ m) p) (hfk_of m p hp) = base :=
          Subtype.ext (Subtype.ext (congrArg Sum.inr (Prod.ext hm rfl)))
        exact heq ▸ hwalk m p hp
      have hdown : ∀ (k : ℕ) (d : H.Dart) (j : Fin N) (r : Fin N)
          (hd : d.fst = w) (hj : j = j₀ ∨ j = j₀.rev) (hr : r.val + k = r₀.val)
          (hx : Sum.inr ((d, j), r) ∉ X),
          ((G.induce Xᶜ).induce (B w)).Reachable
            ⟨⟨Sum.inr ((d, j), r), hx⟩, by
              simp only [B, show ∃ u, H.Adj w u from ⟨u₀, hu₀⟩, ↓reduceDIte]
              exact ⟨d, j, r, rfl, hd, Or.inr ⟨hj, by omega⟩⟩⟩
            (mkRing (d, j) hd) := fun k ↦ by
        induction k with
        | zero =>
          intro d j r hd hj hr hx
          have hreq : r = r₀ := Fin.ext (by omega)
          subst hreq; exact Reachable.refl _
        | succ n ihn =>
          intro d j r hd hj hr hx
          have hr₀_lt := r₀.isLt
          have hlt : r.val + 1 < N := by omega
          let r' : Fin N := ⟨r.val + 1, hlt⟩
          have hx' : Sum.inr ((d, j), r') ∉ X :=
            hj.elim (fun h ↦ h ▸ (hj₀ d r').1) (fun h ↦ h ▸ (hj₀ d r').2)
          let v₁ : B w := ⟨⟨Sum.inr ((d, j), r), hx⟩, by
            simp only [B, show ∃ u, H.Adj w u from ⟨u₀, hu₀⟩, ↓reduceDIte]
            exact ⟨d, j, r, rfl, hd, Or.inr ⟨hj, by omega⟩⟩⟩
          let v₂ : B w := ⟨⟨Sum.inr ((d, j), r'), hx'⟩, by
            simp only [B, show ∃ u, H.Adj w u from ⟨u₀, hu₀⟩, ↓reduceDIte]
            exact ⟨d, j, r', rfl, hd, Or.inr ⟨hj, show r.val + 1 ≤ r₀.val by omega⟩⟩⟩
          have hstep : ((G.induce Xᶜ).induce (B w)).Adj v₁ v₂ :=
            show G.Adj (Sum.inr ((d, j), r)) (Sum.inr ((d, j), r')) from
              sum_adj_inr.mpr ⟨2, fun ⟨h1, _⟩ ↦ by dsimp only at h1; omega,
                by simp [thickStep_two, hlt, r']⟩
          exact hstep.reachable.trans (ihn d j r' hd hj (show r'.val + n = r₀.val by
            dsimp only [r']; omega) hx')
      refine ⟨fun x y ↦ ?_⟩
      have hto : ∀ z : B w, ((G.induce Xᶜ).induce (B w)).Reachable z base := fun z ↦ by
        have hz := z.property
        simp only [B, show ∃ u, H.Adj w u from ⟨u₀, hu₀⟩, ↓reduceDIte] at hz
        obtain ⟨d, j, r, heq, hd, hcase⟩ := hz
        rcases hcase with hreq | ⟨hj, hle⟩
        · have hz_eq : z = mkRing (d, j) hd := Subtype.ext (Subtype.ext (heq.trans (hreq ▸ rfl)))
          rw [hz_eq]; exact hring (d, j) hd
        · have hx : Sum.inr ((d, j), r) ∉ X := heq ▸ z.val.property
          have hz_eq : z = ⟨⟨Sum.inr ((d, j), r), hx⟩, by
              simp only [B, show ∃ u, H.Adj w u from ⟨u₀, hu₀⟩, ↓reduceDIte]
              exact ⟨d, j, r, rfl, hd, Or.inr ⟨hj, hle⟩⟩⟩ := Subtype.ext (Subtype.ext heq)
          rw [hz_eq]
          exact (hdown (r₀.val - r.val) d j r hd hj (by omega) hx).trans (hring (d, j) hd)
      exact (hto x).trans (hto y).symm
    · let pt : B w := ⟨⟨Sum.inl (⟨w, hw⟩, (hiso_ex ⟨w, hw⟩).choose),
        (hiso_ex ⟨w, hw⟩).choose_spec⟩, by simp [B, hw]⟩
      have _ : Nonempty (B w) := ⟨pt⟩
      refine ⟨fun x y ↦ ?_⟩
      have hx : x = pt := Subtype.ext (by simpa [B, hw] using x.property)
      have hy : y = pt := Subtype.ext (by simpa [B, hw] using y.property)
      rw [hx, hy]
  · intro w₁ w₂ hne; refine Set.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
    by_cases h1 : ∃ u, H.Adj w₁ u <;> by_cases h2 : ∃ u, H.Adj w₂ u
    · simp only [B, h1, h2, ↓reduceDIte, Set.mem_ofPred_eq] at hv₁ hv₂
      obtain ⟨d₁, j₁, r₁, heq₁, hf₁, _⟩ := hv₁; obtain ⟨d₂, j₂, r₂, heq₂, hf₂, _⟩ := hv₂
      have hd : d₁ = d₂ := by
        have := Sum.inr.inj (heq₁.symm.trans heq₂); exact congrArg (fun z ↦ z.1.1) this
      exact hne (hf₁.symm.trans (hd ▸ hf₂))
    · simp only [B, h1, h2, ↓reduceDIte, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hv₁ hv₂
      obtain ⟨_, _, _, heq₁, _, _⟩ := hv₁; rw [hv₂] at heq₁; exact Sum.inl_ne_inr heq₁
    · simp only [B, h1, h2, ↓reduceDIte, Set.mem_ofPred_eq, Set.mem_singleton_iff] at hv₁ hv₂
      obtain ⟨_, _, _, heq₂, _, _⟩ := hv₂; rw [hv₁] at heq₂; exact Sum.inl_ne_inr heq₂
    · simp only [B, h1, h2, ↓reduceDIte, Set.mem_singleton_iff] at hv₁ hv₂
      have := Prod.mk.inj (Sum.inl.inj (congrArg Subtype.val (hv₁.symm.trans hv₂)))
      exact hne (congrArg Subtype.val this.1)
  · intro u v huv
    let d : H.Dart := ⟨(u, v), huv⟩
    let x : Vc := ⟨Sum.inr ((d, j₀), ⟨0, hN0⟩), (hj₀ d ⟨0, hN0⟩).1⟩
    let y : Vc := ⟨Sum.inr ((d.symm, j₀.rev), ⟨0, hN0⟩), (hj₀ d.symm ⟨0, hN0⟩).2⟩
    refine ⟨x, ?_, y, ?_, show G.Adj _ _ from
      sum_adj_inr.mpr ⟨0, fun h ↦ by simp at h, by simp [thickStep_zero]⟩⟩
    · simp only [B, show ∃ w, H.Adj u w from ⟨v, huv⟩, ↓reduceDIte]
      exact ⟨d, j₀, ⟨0, hN0⟩, rfl, rfl, Or.inr ⟨Or.inl rfl, Nat.zero_le _⟩⟩
    · simp only [B, show ∃ w, H.Adj v w from ⟨u, huv.symm⟩, ↓reduceDIte]
      exact ⟨d.symm, j₀.rev, ⟨0, hN0⟩, rfl, rfl, Or.inr ⟨Or.inr rfl, Nat.zero_le _⟩⟩

/-- For every finite simple graph `H` and integer `M`, there exists a finite simple graph `G`
(in any target universe `v`) with `G.graphGenus ≤ H.graphGenus` such that deleting any at most
`M` vertices from `G` still leaves an `H`-minor. -/
theorem exists_thickening_graphGenus_le_and_isMinor_induce_compl {W : Type u} [Finite W]
    (H : SimpleGraph W) (M : ℕ) :
    ∃ (V : Type v) (_ : Finite V) (G : SimpleGraph V),
      G.graphGenus ≤ H.graphGenus ∧
      ∀ X : Set V, X.ncard ≤ M → IsMinor H (G.induce Xᶜ) := by
  obtain ⟨ρ, hρ, hgen⟩ := exists_isGraphRotation_rotationGenus_eq_graphGenus H
  let W_iso := {w : W // ¬ ∃ u, H.Adj w u}
  let N := 2 * M + 3
  let V₀ := W_iso × Fin (M + 1) ⊕ (H.Dart × Fin N) × Fin N
  let G₀ : SimpleGraph V₀ :=
    (⊥ : SimpleGraph (W_iso × Fin (M + 1))) ⊕g thickGraph H ρ N (by omega)
  have _ : Finite H.Dart := Finite.of_injective Dart.toProd Dart.toProd_injective
  have _ : Finite V₀ := inferInstance
  have hbot : (⊥ : SimpleGraph (W_iso × Fin (M + 1))).graphGenus = 0 := by
    have hempty : IsEmpty (⊥ : SimpleGraph (W_iso × Fin (M + 1))).Dart := ⟨fun d ↦ d.adj⟩
    have hrot : IsGraphRotation (⊥ : SimpleGraph (W_iso × Fin (M + 1))) 1 := fun d ↦ hempty.elim d
    have hrg : rotationGenus (⊥ : SimpleGraph (W_iso × Fin (M + 1))) 1 = 0 := by
      let _ : Fintype (⊥ : SimpleGraph (W_iso × Fin (M + 1))).Dart := Fintype.ofIsEmpty
      have h2 := two_mul_rotationGenus (⊥ : SimpleGraph (W_iso × Fin (M + 1))) 1
      have hcard : Nat.card (orbitRel.Quotient
          (Subgroup.closure ({1, dartSymmPerm (⊥ : SimpleGraph (W_iso × Fin (M + 1)))} :
            Set (Perm (⊥ : SimpleGraph (W_iso × Fin (M + 1))).Dart)))
          (⊥ : SimpleGraph (W_iso × Fin (M + 1))).Dart) = 0 := by
        have : IsEmpty (orbitRel.Quotient
            (Subgroup.closure ({1, dartSymmPerm (⊥ : SimpleGraph (W_iso × Fin (M + 1)))} :
              Set (Perm (⊥ : SimpleGraph (W_iso × Fin (M + 1))).Dart)))
            (⊥ : SimpleGraph (W_iso × Fin (M + 1))).Dart) :=
          ⟨fun q ↦ Quotient.inductionOn q fun d ↦ hempty.elim d⟩
        exact Nat.card_eq_zero.mpr (Or.inl this)
      have hχ : dartEulerChar (1 : Perm (⊥ : SimpleGraph (W_iso × Fin (M + 1))).Dart)
          (dartSymmPerm _) = 0 := by
        rw [dartEulerChar_eq_sum_sub_card, orbitCount_def, orbitCount_def, orbitCount_def]
        have hq : ∀ σ : Perm (⊥ : SimpleGraph (W_iso × Fin (M + 1))).Dart,
            Nat.card (Quotient (SameCycle.setoid σ)) = 0 := fun σ ↦
          Nat.card_eq_zero.mpr (Or.inl ⟨fun q ↦ Quotient.inductionOn q fun d ↦ hempty.elim d⟩)
        rw [hq, hq, hq, Fintype.card_eq_zero]; rfl
      omega
    exact Nat.eq_zero_of_le_zero ((graphGenus_le_rotationGenus hrot).trans (le_of_eq hrg))
  have hgen₀ : G₀.graphGenus ≤ H.graphGenus := by
    rw [graphGenus_sum, hbot, Nat.zero_add, ← hgen]
    exact thickGraph_graphGenus_le hρ N (by omega)
  let e : V₀ ≃ ULift.{v} (Fin (Nat.card V₀)) := (Finite.equivFin V₀).trans Equiv.ulift.symm
  let G : SimpleGraph (ULift.{v} (Fin (Nat.card V₀))) := G₀.comap e.symm
  let iso : G₀ ≃g G := { toEquiv := e, map_rel_iff' := by simp [G] }
  refine ⟨ULift.{v} (Fin (Nat.card V₀)), inferInstance, G, by rwa [← iso.graphGenus_eq],
    fun X hX ↦ ?_⟩
  have hX' : (e ⁻¹' X).ncard ≤ M := by
    have heq : (e ⁻¹' X) = e.symm '' X := by
      ext z
      exact ⟨fun hz ↦ ⟨e z, hz, e.symm_apply_apply z⟩,
        fun ⟨y, hy, h⟩ ↦ by simpa [Set.mem_preimage, ← h] using hy⟩
    rwa [heq, Set.ncard_image_of_injective X e.symm.injective]
  have hmin₀ : IsMinor H (G₀.induce (e ⁻¹' X)ᶜ) :=
    exists_thickening_minor_survival H hρ M (e ⁻¹' X) hX'
  let isoC : G₀.induce (e ⁻¹' X)ᶜ ≃g G.induce Xᶜ :=
    { toEquiv :=
        { toFun := fun z ↦ ⟨e z.val, z.property⟩
          invFun := fun z ↦ ⟨e.symm z.val, fun h ↦ z.property (by simpa [Set.mem_preimage] using h)⟩
          left_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _)
          right_inv := fun _ ↦ Subtype.ext (e.apply_symm_apply _) }
      map_rel_iff' := fun {a b} ↦ iso.map_rel_iff }
  exact isoC.isMinor_congr_right.mp hmin₀

/-- Converse direction of the Planar-Minor Erdős–Pósa Theorem via orientable combinatorial genus:
no finite simple graph of positive genus satisfies the Erdős–Pósa property for minors. -/
theorem not_hasMinorErdosPosaProperty_of_graphGenus_pos {W : Type u} [Finite W]
    {H : SimpleGraph W} (hpos : 0 < H.graphGenus) :
    ¬ HasMinorErdosPosaProperty.{v} H := by
  rintro ⟨f, hf⟩
  obtain ⟨V, _, G, hgen, hsurv⟩ :=
    exists_thickening_graphGenus_le_and_isMinor_induce_compl.{u, v} H (f 2)
  rcases hf G 2 (by omega) with hpack | ⟨X, hX, hno⟩
  · have hle : (H ⊕g H).graphGenus ≤ G.graphGenus := hpack.isMinor_sum.graphGenus_le
    rw [graphGenus_sum] at hle; omega
  · exact hno (hsurv X hX)

end SimpleGraph
