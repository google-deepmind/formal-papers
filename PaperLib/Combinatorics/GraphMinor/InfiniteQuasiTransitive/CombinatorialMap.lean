module

public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor
public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Finite Combinatorial Maps, Map Operations, and Euler's Inequality

This module develops a self-contained (under standard Lean axioms) theory of finite combinatorial
maps (rotation
systems) on `SimpleGraph`:

1. **Permutation orbit counting**: `SimpleGraph.cmPermOrb`, swap orbit splitting/merging,
   and single/double point-skipping permutations (`skipPt`, `delPt`, `delTwo`).
2. **Combinatorial maps (`SimpleGraph.CombMap`)**: dart involutions `α`, vertex rotations `σ`,
   face permutations `φ = σ * α`, underlying simple graphs `toSimpleGraph`, edge/face/component
   counts, Euler characteristic `eulerChar`, planarity `IsPlanar`, and vertex reindexing.
3. **Map operations & Euler's inequality**: edge deletion `deleteEdge`, non-loop edge contraction
   `contractEdge`, isolated vertex deletion `deleteIsoVertex`, Euler's inequality
   `CombMap.eulerChar_le`, and preservation of planarity under deletion and contraction.

Downstream consequences (simple planar edge bounds, minor realization, Wagner planarity, and the
$\mathbb{F}_2$ combinatorial Jordan curve theorem) are developed in `JordanCurve.lean`.

## Main declarations

* `SimpleGraph.cmPermOrb`
* `SimpleGraph.CombMap`
* `SimpleGraph.CombMap.deleteEdge`, `SimpleGraph.CombMap.contractEdge`,
  `SimpleGraph.CombMap.deleteIsoVertex`
* `SimpleGraph.CombMap.eulerChar_le`
* `SimpleGraph.CombMap.isPlanar_deleteEdge`, `SimpleGraph.CombMap.isPlanar_contractEdge`,
  `SimpleGraph.CombMap.isPlanar_deleteIsoVertex`
-/

@[expose] public section

namespace SimpleGraph

/-! ### Section 1: Permutation Orbit Counting and Point Skipping -/

section PermOrbits

variable {X Y : Type*}

private lemma apply_zpow_of_inv {Z : Type*} (f : X → Z) (p : Equiv.Perm X)
    (h : ∀ x, f (p x) = f x) (k : ℤ) (x : X) : f ((p ^ k) x) = f x := by
  have hinv : ∀ y, f (p⁻¹ y) = f y := fun y ↦ by
    have h1 := h (p⁻¹ y)
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.coe_one, id_eq] at h1
    exact h1.symm
  induction k with
  | zero => rfl
  | succ i ih => rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply, h, ih]
  | pred i ih =>
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hinv, ih]

private lemma perm_zpow_congr (e : X ≃ Y) (p : Equiv.Perm X) (q : Equiv.Perm Y)
    (h : ∀ x, e (p x) = q (e x)) (k : ℤ) (x : X) : e ((p ^ k) x) = (q ^ k) (e x) := by
  have hinv : ∀ y, e (p⁻¹ y) = q⁻¹ (e y) := fun y ↦ by
    apply q.injective
    have h1 : q (q⁻¹ (e y)) = e y := by rw [← Equiv.Perm.mul_apply, mul_inv_cancel]; rfl
    have h2 : p (p⁻¹ y) = y := by rw [← Equiv.Perm.mul_apply, mul_inv_cancel]; rfl
    rw [h1, ← h, h2]
  induction k with
  | zero => rfl
  | succ i ih => rw [add_comm, zpow_one_add, zpow_one_add, Equiv.Perm.mul_apply,
      Equiv.Perm.mul_apply, h, ih]
  | pred i ih => rw [sub_eq_add_neg, add_comm, zpow_add, zpow_add, zpow_neg_one, zpow_neg_one,
      Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hinv, ih]

private lemma card_subtype_ne [Fintype X] [DecidableEq X] (a : X) :
    Fintype.card {x : X // x ≠ a} + 1 = Fintype.card X := by
  rw [Fintype.card_subtype]
  have h : (Finset.univ.filter fun x : X ↦ x ≠ a) = Finset.univ.erase a := by
    ext x; simp [Finset.mem_erase]
  rw [h, Finset.card_erase_add_one (Finset.mem_univ a), Finset.card_univ]

private lemma natCard_option_eq [Finite X] : Nat.card (Option X) = Nat.card X + 1 := by
  have _ : Fintype X := Fintype.ofFinite X
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]

/-- Number of cycles (orbits) of a permutation `p` on a type `X`. -/
noncomputable def cmPermOrb (p : Equiv.Perm X) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid p))

lemma permOrbitCount_eq_card (p : Equiv.Perm X)
    [Fintype (Quotient (Equiv.Perm.SameCycle.setoid p))] :
    cmPermOrb p = Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid p)) :=
  Nat.card_eq_fintype_card

lemma permOrbitCount_of_isEmpty [IsEmpty X] (p : Equiv.Perm X) :
    cmPermOrb p = 0 := by
  have _ : IsEmpty (Quotient (Equiv.Perm.SameCycle.setoid p)) :=
    ⟨fun q ↦ Quotient.inductionOn q isEmptyElim⟩
  simp [cmPermOrb]

lemma cmPermOrb_congr (e : X ≃ Y) (p : Equiv.Perm X)
    (q : Equiv.Perm Y) (h : ∀ x, e (p x) = q (e x)) :
    cmPermOrb p = cmPermOrb q := by
  have hsc : ∀ x₁ x₂, p.SameCycle x₁ x₂ ↔ q.SameCycle (e x₁) (e x₂) := fun x₁ x₂ ↦
    ⟨fun ⟨k, hk⟩ ↦ ⟨k, (perm_zpow_congr e p q h k x₁).symm.trans (congrArg e hk)⟩,
     fun ⟨k, hk⟩ ↦ ⟨k, e.injective ((perm_zpow_congr e p q h k x₁).trans hk)⟩⟩
  unfold cmPermOrb
  refine Nat.card_congr (Equiv.ofBijective
    (Quotient.lift (fun x ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid q) (e x)) fun _ _ hx ↦
      Quotient.sound ((hsc _ _).mp hx)) ⟨?_, ?_⟩)
  · intro c₁ c₂ hEq
    refine Quotient.inductionOn₂ c₁ c₂ (fun x₁ x₂ hEq ↦
      Quotient.sound ((hsc x₁ x₂).mpr (Quotient.exact hEq))) hEq
  · intro c
    refine Quotient.inductionOn c fun y ↦
      ⟨Quotient.mk (Equiv.Perm.SameCycle.setoid p) (e.symm y), by simp⟩

lemma permOrbitCount_mul_comm (p q : Equiv.Perm X) :
    cmPermOrb (p * q) = cmPermOrb (q * p) :=
  cmPermOrb_congr q (p * q) (q * p) fun _ ↦ rfl

private lemma swap_mul_sameCycle_imp [DecidableEq X] [Finite X] {p : Equiv.Perm X} {a b : X}
    (hab : p.SameCycle a b) {x y : X} (hxy : (Equiv.swap a b * p).SameCycle x y) :
    p.SameCycle x y := by
  have hstep : ∀ z, p.SameCycle z ((Equiv.swap a b * p) z) := fun z ↦ by
    rw [Equiv.Perm.mul_apply]
    by_cases hza : p z = a
    · rw [hza, Equiv.swap_apply_left]
      exact (hza ▸ Equiv.Perm.SameCycle.rfl.apply_right).trans hab
    · by_cases hzb : p z = b
      · rw [hzb, Equiv.swap_apply_right]
        exact (hzb ▸ Equiv.Perm.SameCycle.rfl.apply_right).trans hab.symm
      · rw [Equiv.swap_apply_of_ne_of_ne hza hzb]
        exact Equiv.Perm.SameCycle.rfl.apply_right
  obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
  rw [← hn]; clear hn hxy
  induction n with
  | zero => exact Equiv.Perm.SameCycle.rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact ih.trans (hstep _)

private lemma swap_mul_not_sameCycle_of_sameCycle [DecidableEq X] [Finite X]
    {p : Equiv.Perm X} {a b : X} (hne : a ≠ b) (hab : p.SameCycle a b) :
    ¬ (Equiv.swap a b * p).SameCycle a b := by
  classical
  let q := Equiv.swap a b * p
  have hex : ∃ n : ℕ, (p ^ n) a = b := hab.exists_nat_pow_eq
  let k := Nat.find hex
  have hk : (p ^ k) a = b := Nat.find_spec hex
  have hkpos : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ hne (by simpa [h0] using hk)
  let A : Set X := {x | ∃ i < k, (p ^ i) a = x}
  have hclosed : ∀ x ∈ A, q x ∈ A := by
    rintro x ⟨i, hi, rfl⟩
    have hpx : p ((p ^ i) a) = (p ^ (i + 1)) a := by rw [pow_succ', Equiv.Perm.mul_apply]
    by_cases hi1 : i + 1 = k
    · refine ⟨0, hkpos, ?_⟩
      change a = Equiv.swap a b (p ((p ^ i) a))
      rw [hpx, hi1, hk, Equiv.swap_apply_right]
    · have hlt : i + 1 < k := by omega
      have hnb : (p ^ (i + 1)) a ≠ b := Nat.find_min hex hlt
      have hna : (p ^ (i + 1)) a ≠ a := fun ha ↦ by
        have hsub : (p ^ (k - (i + 1))) a = b := by
          calc (p ^ (k - (i + 1))) a = (p ^ (k - (i + 1))) ((p ^ (i + 1)) a) := by rw [ha]
            _ = (p ^ (k - (i + 1) + (i + 1))) a := by rw [← Equiv.Perm.mul_apply, ← pow_add]
            _ = b := by rw [Nat.sub_add_cancel (by omega)]; exact hk
        exact Nat.find_min hex (by omega : k - (i + 1) < k) hsub
      refine ⟨i + 1, hlt, ?_⟩
      change (p ^ (i + 1)) a = Equiv.swap a b (p ((p ^ i) a))
      rw [hpx, Equiv.swap_apply_of_ne_of_ne hna hnb]
  have hmem : ∀ n : ℕ, (q ^ n) a ∈ A := fun n ↦ by
    induction n with
    | zero => exact ⟨0, hkpos, rfl⟩
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hclosed _ ih
  intro hqab
  obtain ⟨n, hn⟩ := hqab.exists_nat_pow_eq
  obtain ⟨i, hi, hia⟩ := hmem n
  exact Nat.find_min hex hi (hia.trans hn)

lemma cmPermOrb_swap_sameCyc [Finite X] [DecidableEq X]
    (p : Equiv.Perm X) {a b : X} (hne : a ≠ b) (hab : p.SameCycle a b) :
    cmPermOrb (Equiv.swap a b * p) = cmPermOrb p + 1 := by
  classical
  let q := Equiv.swap a b * p
  have hnotab : ¬ q.SameCycle a b := swap_mul_not_sameCycle_of_sameCycle hne hab
  have hother : ∀ {x y : X}, ¬ p.SameCycle a x → (q.SameCycle x y ↔ p.SameCycle x y) := by
    intro x y hnx
    refine ⟨swap_mul_sameCycle_imp hab, fun hxy ↦ ?_⟩
    obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
    have hpow : ∀ m : ℕ, (q ^ m) x = (p ^ m) x := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
        have hna : p ((p ^ m) x) ≠ a := fun h ↦
          hnx (h ▸ (Equiv.Perm.SameCycle.rfl.pow_right (n := m)).apply_right).symm
        have hnb : p ((p ^ m) x) ≠ b := fun h ↦
          hnx (hab.trans (h ▸ (Equiv.Perm.SameCycle.rfl.pow_right (n := m)).apply_right).symm)
        exact Equiv.swap_apply_of_ne_of_ne hna hnb
    exact ⟨n, by simpa [hn] using hpow n⟩
  have hsplit : ∀ {x : X}, p.SameCycle a x → q.SameCycle a x ∨ q.SameCycle b x := by
    intro x hax; obtain ⟨n, hn⟩ := hax.exists_nat_pow_eq; rw [← hn]; clear hn hax
    induction n with
    | zero => exact Or.inl Equiv.Perm.SameCycle.rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      set y := (p ^ n) a
      by_cases hpa : p y = a
      · rw [hpa]; exact Or.inl Equiv.Perm.SameCycle.rfl
      · by_cases hpb : p y = b
        · rw [hpb]; exact Or.inr Equiv.Perm.SameCycle.rfl
        · have hqy : q y = p y := Equiv.swap_apply_of_ne_of_ne hpa hpb
          exact ih.elim (fun h ↦ Or.inl (hqy ▸ h.apply_right))
            (fun h ↦ Or.inr (hqy ▸ h.apply_right))
  let proj : Quotient (Equiv.Perm.SameCycle.setoid q) →
      Quotient (Equiv.Perm.SameCycle.setoid p) :=
    Quotient.lift (fun x ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid p) x) fun _ _ h ↦
      Quotient.sound (swap_mul_sameCycle_imp hab h)
  let qb := Quotient.mk (Equiv.Perm.SameCycle.setoid q) b
  let qa := Quotient.mk (Equiv.Perm.SameCycle.setoid q) a
  let g : Quotient (Equiv.Perm.SameCycle.setoid q) →
      Option (Quotient (Equiv.Perm.SameCycle.setoid p)) :=
    fun c ↦ if c = qb then none else some (proj c)
  have hg_bij : Function.Bijective g := by
    constructor
    · intro c₁ c₂ hEq
      dsimp only [g] at hEq
      by_cases h1 : c₁ = qb <;> by_cases h2 : c₂ = qb <;> simp only [h1, h2, ↓reduceIte] at hEq
      · exact h1.trans h2.symm
      · simp at hEq
      · simp at hEq
      · have hp : proj c₁ = proj c₂ := Option.some.inj hEq
        refine Quotient.inductionOn₂ c₁ c₂ (fun x₁ x₂ hp h1 h2 ↦ ?_) hp h1 h2
        have hx : p.SameCycle x₁ x₂ := Quotient.exact hp
        by_cases ha1 : p.SameCycle a x₁
        · have hq1 := (hsplit ha1).resolve_right fun hb ↦ h1 (Quotient.sound hb.symm)
          have hq2 := (hsplit (ha1.trans hx)).resolve_right fun hb ↦ h2 (Quotient.sound hb.symm)
          exact Quotient.sound (hq1.symm.trans hq2)
        · exact Quotient.sound ((hother ha1).mpr hx)
    · rintro (rfl | c)
      · exact ⟨qb, by simp [g]⟩
      · refine Quotient.inductionOn c fun x ↦ ?_
        by_cases hax : p.SameCycle a x
        · have hne_q : qa ≠ qb := fun h ↦ hnotab (Quotient.exact h)
          refine ⟨qa, ?_⟩
          simp only [g, hne_q, ↓reduceIte, Option.some.injEq]
          exact Quotient.sound hax
        · have hne_q : Quotient.mk (Equiv.Perm.SameCycle.setoid q) x ≠ qb := fun h ↦
            hax (hab.trans (swap_mul_sameCycle_imp hab (Quotient.exact h)).symm)
          exact ⟨Quotient.mk (Equiv.Perm.SameCycle.setoid q) x, by simp [g, hne_q, proj]⟩
  unfold cmPermOrb
  rw [Nat.card_congr (Equiv.ofBijective g hg_bij), natCard_option_eq]

lemma cmPermOrb_swap_not_sameCyc [Finite X] [DecidableEq X]
    (p : Equiv.Perm X) {a b : X} (hne : a ≠ b) (hnab : ¬ p.SameCycle a b) :
    cmPermOrb (Equiv.swap a b * p) + 1 = cmPermOrb p := by
  classical
  let q := Equiv.swap a b * p
  have hqab : q.SameCycle a b := by
    have hex : ∃ n : ℕ, 0 < n ∧ (p ^ n) a = a :=
      ⟨orderOf p, orderOf_pos p, by rw [pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]⟩
    let k := Nat.find hex
    have hk : 0 < k ∧ (p ^ k) a = a := Nat.find_spec hex
    have hpow : ∀ i ≤ k - 1, (q ^ i) a = (p ^ i) a := fun i ↦ by
      induction i with
      | zero => intro _; rfl
      | succ i ih =>
        intro hi
        rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega), pow_succ', Equiv.Perm.mul_apply]
        have hna : p ((p ^ i) a) ≠ a := fun h ↦
          Nat.find_min hex (by omega : i + 1 < k)
            ⟨by omega, by rwa [pow_succ', Equiv.Perm.mul_apply]⟩
        have hnb : p ((p ^ i) a) ≠ b := fun h ↦
          hnab (h ▸ (Equiv.Perm.SameCycle.rfl.pow_right (n := i)).apply_right)
        exact Equiv.swap_apply_of_ne_of_ne hna hnb
    have hqk : (q ^ k) a = b := by
      have hk1 : k = (k - 1) + 1 := by omega
      conv_lhs => rw [hk1, pow_succ', Equiv.Perm.mul_apply]
      rw [hpow (k - 1) le_rfl]
      change Equiv.swap a b (p ((p ^ (k - 1)) a)) = b
      have hpk : p ((p ^ (k - 1)) a) = a := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ', ← hk1, hk.2]
      rw [hpk, Equiv.swap_apply_left]
    exact ⟨k, by simpa using hqk⟩
  have hres := cmPermOrb_swap_sameCyc q hne hqab
  have hpq : Equiv.swap a b * q = p := by simp [q, ← mul_assoc]
  rw [hpq] at hres
  exact hres.symm

/-- The permutation obtained from `p` by fixing `a` and skipping `a` in its cycle. -/
def skipPt [DecidableEq X] (p : Equiv.Perm X) (a : X) : Equiv.Perm X :=
  Equiv.swap a (p a) * p

@[simp]
lemma skipPt_self [DecidableEq X] (p : Equiv.Perm X) (a : X) : skipPt p a a = a := by
  simp [skipPt]

lemma skipPt_apply_of_ne [DecidableEq X] (p : Equiv.Perm X) {a x : X} (hx : x ≠ a) :
    skipPt p a x = if p x = a then p a else p x := by
  dsimp only [skipPt]; rw [Equiv.Perm.mul_apply]
  split_ifs with h
  · rw [h, Equiv.swap_apply_left]
  · exact Equiv.swap_apply_of_ne_of_ne h fun h' ↦ hx (p.injective h')

lemma skipPt_mul_of_fixed [DecidableEq X] (p q : Equiv.Perm X) {a : X} (hq : q a = a) :
    skipPt p a * q = skipPt (p * q) a := by
  simp [skipPt, hq, mul_assoc]

/-- Restriction of `skipPt p a` to `{x : X // x ≠ a}`. -/
def delPt [DecidableEq X] (p : Equiv.Perm X) (a : X) : Equiv.Perm {x : X // x ≠ a} :=
  (skipPt p a).subtypePerm fun _ ↦
    ⟨fun hx h ↦ hx (h ▸ skipPt_self p a),
     fun hx h ↦ hx ((skipPt p a).injective (h.trans (skipPt_self p a).symm))⟩

@[simp]
lemma coe_delPt [DecidableEq X] (p : Equiv.Perm X) (a : X) (x : {x : X // x ≠ a}) :
    (delPt p a x : X) = skipPt p a x.val := rfl

lemma sameCycle_delPt_iff [DecidableEq X] [Finite X] (p : Equiv.Perm X) (a : X)
    (x y : {x : X // x ≠ a}) :
    (delPt p a).SameCycle x y ↔ p.SameCycle x.val y.val := by
  rw [delPt, Equiv.Perm.sameCycle_subtypePerm]
  by_cases hpa : p a = a
  · have hsp : skipPt p a = p := by ext z; simp [skipPt, hpa]
    rw [hsp]
  · refine ⟨swap_mul_sameCycle_imp Equiv.Perm.SameCycle.rfl.apply_right, fun hxy ↦ ?_⟩
    obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
    have haux : ∀ m : ℕ, (p ^ m) x.val ≠ a → (skipPt p a).SameCycle x.val ((p ^ m) x.val) :=
        fun m ↦ by
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm
        cases m with
        | zero => exact Equiv.Perm.SameCycle.rfl
        | succ m =>
          by_cases hpm : (p ^ m) x.val = a
          · cases m with
            | zero => exact absurd hpm x.property
            | succ m =>
              have hm' : (p ^ m) x.val ≠ a := fun h ↦ hpa (by
                have h1 : (p ^ (m + 1)) x.val = p ((p ^ m) x.val) := by
                  rw [pow_succ', Equiv.Perm.mul_apply]
                rw [hpm, h] at h1; exact h1.symm)
              have h2 : skipPt p a ((p ^ m) x.val) = (p ^ (m + 2)) x.val := by
                rw [skipPt_apply_of_ne p hm']
                have hpm1 : p ((p ^ m) x.val) = a := by rwa [← Equiv.Perm.mul_apply, ← pow_succ']
                simp only [hpm1, ↓reduceIte]; rw [pow_succ', Equiv.Perm.mul_apply, hpm]
              exact (ih m (by omega) hm').trans (h2 ▸ Equiv.Perm.SameCycle.rfl.apply_right)
          · have h2 : skipPt p a ((p ^ m) x.val) = (p ^ (m + 1)) x.val := by
              rw [skipPt_apply_of_ne p hpm]
              have hne : p ((p ^ m) x.val) ≠ a := by rwa [← Equiv.Perm.mul_apply, ← pow_succ']
              simp only [hne, ↓reduceIte]; rw [pow_succ', Equiv.Perm.mul_apply]
            exact (ih m (by omega) hpm).trans (h2 ▸ Equiv.Perm.SameCycle.rfl.apply_right)
    rw [← hn]; exact haux n (hn ▸ y.property)

lemma permOrbitCount_delPt [Finite X] [DecidableEq X] (p : Equiv.Perm X) (a : X) :
    cmPermOrb (delPt p a) + (if p a = a then 1 else 0) = cmPermOrb p := by
  classical
  let q := delPt p a
  let sp := skipPt p a
  have hsp_a : sp a = a := skipPt_self p a
  let f : Option (Quotient (Equiv.Perm.SameCycle.setoid q)) →
      Quotient (Equiv.Perm.SameCycle.setoid sp) := fun o ↦
    match o with
    | none => Quotient.mk _ a
    | some c => Quotient.liftOn c (fun x ↦ Quotient.mk _ x.val) fun _ _ h ↦
        Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.mp h)
  have hf_bij : Function.Bijective f := by
    constructor
    · rintro (rfl | c₁) (rfl | c₂) hEq
      · rfl
      · refine Quotient.inductionOn c₂ (fun x₂ hEq ↦
          absurd ((Quotient.exact hEq).eq_of_left hsp_a).symm x₂.property) hEq
      · refine Quotient.inductionOn c₁ (fun x₁ hEq ↦
          absurd ((Quotient.exact hEq).eq_of_right hsp_a) x₁.property) hEq
      · congr 1
        refine Quotient.inductionOn₂ c₁ c₂ (fun _ _ hEq ↦
          Quotient.sound (Equiv.Perm.sameCycle_subtypePerm.mpr (Quotient.exact hEq))) hEq
    · intro c
      refine Quotient.inductionOn c fun x ↦ ?_
      by_cases hx : x = a
      · subst hx; exact ⟨none, rfl⟩
      · exact ⟨some (Quotient.mk _ ⟨x, hx⟩), rfl⟩
  have h1 : cmPermOrb (delPt p a) + 1 = cmPermOrb sp := by
    unfold cmPermOrb; rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), natCard_option_eq]
  by_cases hpa : p a = a
  · simp only [hpa, ↓reduceIte]
    have hsp : sp = p := by ext z; simp [sp, skipPt, hpa]
    rwa [hsp] at h1
  · simp only [hpa, ↓reduceIte, add_zero]
    have h2 : cmPermOrb sp = cmPermOrb p + 1 :=
      cmPermOrb_swap_sameCyc p (Ne.symm hpa) Equiv.Perm.SameCycle.rfl.apply_right
    omega

/-- Two-step point skipping: fixes `a` then `b` (for `a ≠ b`). -/
def skipTwo [DecidableEq X] (p : Equiv.Perm X) (a b : X) : Equiv.Perm X :=
  skipPt (skipPt p a) b

lemma skipTwo_fst [DecidableEq X] (p : Equiv.Perm X) {a b : X} (hab : a ≠ b) :
    skipTwo p a b a = a := by
  dsimp only [skipTwo]; rw [skipPt_apply_of_ne _ hab, skipPt_self]; simp [hab]

lemma skipTwo_snd [DecidableEq X] (p : Equiv.Perm X) (a b : X) :
    skipTwo p a b b = b := skipPt_self (skipPt p a) b

lemma skipTwo_mul_of_fixed [DecidableEq X] (p q : Equiv.Perm X) {a b : X}
    (ha : q a = a) (hb : q b = b) :
    skipTwo p a b * q = skipTwo (p * q) a b := by
  dsimp only [skipTwo]; rw [skipPt_mul_of_fixed _ _ hb, skipPt_mul_of_fixed _ _ ha]

/-- Restriction of `skipTwo p a b` to `{x : X // x ≠ a ∧ x ≠ b}`. -/
def delTwo [DecidableEq X] (p : Equiv.Perm X) {a b : X} (hab : a ≠ b) :
    Equiv.Perm {x : X // x ≠ a ∧ x ≠ b} :=
  (skipTwo p a b).subtypePerm fun x ↦
    ⟨fun ⟨ha, hb⟩ ↦ ⟨fun h ↦ ha (by rw [h]; exact skipTwo_fst p hab),
       fun h ↦ hb (by rw [h]; exact skipTwo_snd p a b)⟩,
     fun ⟨ha, hb⟩ ↦ ⟨fun h ↦ ha ((skipTwo p a b).injective (h.trans (skipTwo_fst p hab).symm)),
       fun h ↦ hb ((skipTwo p a b).injective (h.trans (skipTwo_snd p a b).symm))⟩⟩

@[simp]
lemma coe_delTwo [DecidableEq X] (p : Equiv.Perm X) {a b : X} (hab : a ≠ b)
    (x : {x : X // x ≠ a ∧ x ≠ b}) : (delTwo p hab x : X) = skipTwo p a b x.val := rfl

private def delTwoEquiv {a b : X} (hab : a ≠ b) :
    {z : X // z ≠ a ∧ z ≠ b} ≃ {z : {w : X // w ≠ a} // z ≠ ⟨b, hab.symm⟩} where
  toFun z := ⟨⟨z.val, z.property.1⟩, fun h ↦ z.property.2 (congrArg Subtype.val h)⟩
  invFun z := ⟨z.val.val, z.val.property, fun h ↦ z.property (Subtype.ext h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma delTwoEquiv_conj [DecidableEq X] (p : Equiv.Perm X) {a b : X} (hab : a ≠ b)
    (z : {z : X // z ≠ a ∧ z ≠ b}) :
    delTwoEquiv hab (delTwo p hab z) = delPt (delPt p a) ⟨b, hab.symm⟩ (delTwoEquiv hab z) := by
  apply Subtype.ext; apply Subtype.ext
  change skipTwo p a b z.val = skipPt (delPt p a) ⟨b, hab.symm⟩ ⟨z.val, z.property.1⟩
  have hzb : (⟨z.val, z.property.1⟩ : {w : X // w ≠ a}) ≠ ⟨b, hab.symm⟩ :=
    fun h ↦ z.property.2 (congrArg Subtype.val h)
  rw [skipPt_apply_of_ne _ hzb]; dsimp only [skipTwo]; rw [skipPt_apply_of_ne _ z.property.2]
  by_cases h1 : skipPt p a z.val = b
  · have h1' : delPt p a ⟨z.val, z.property.1⟩ = ⟨b, hab.symm⟩ := Subtype.ext h1
    simp only [h1, h1', ↓reduceIte]; rfl
  · have h1' : delPt p a ⟨z.val, z.property.1⟩ ≠ ⟨b, hab.symm⟩ :=
      fun h ↦ h1 (congrArg Subtype.val h)
    simp only [h1, h1', ↓reduceIte]; rfl

lemma sameCycle_delTwo_iff [DecidableEq X] [Finite X] (p : Equiv.Perm X) {a b : X}
    (hab : a ≠ b) (x y : {x : X // x ≠ a ∧ x ≠ b}) :
    (delTwo p hab).SameCycle x y ↔ p.SameCycle x.val y.val := by
  let e := delTwoEquiv hab
  have hsc1 : (delTwo p hab).SameCycle x y ↔
      (delPt (delPt p a) ⟨b, hab.symm⟩).SameCycle (e x) (e y) :=
    ⟨fun ⟨k, hk⟩ ↦ ⟨k, (perm_zpow_congr e _ _ (delTwoEquiv_conj p hab) k x).symm.trans
      (congrArg e hk)⟩,
     fun ⟨k, hk⟩ ↦ ⟨k, e.injective ((perm_zpow_congr e _ _ (delTwoEquiv_conj p hab) k x).trans hk)⟩⟩
  rw [hsc1, sameCycle_delPt_iff, sameCycle_delPt_iff]; rfl

lemma permOrbitCount_delTwo [Finite X] [DecidableEq X] (p : Equiv.Perm X) {a b : X}
    (hab : a ≠ b) :
    cmPermOrb (delTwo p hab) + (if p a = a then 1 else 0) +
      (if skipPt p a b = b then 1 else 0) = cmPermOrb p := by
  have h1 := cmPermOrb_congr (delTwoEquiv hab) (delTwo p hab)
    (delPt (delPt p a) ⟨b, hab.symm⟩) (delTwoEquiv_conj p hab)
  have h2 := permOrbitCount_delPt (delPt p a) ⟨b, hab.symm⟩
  have h3 := permOrbitCount_delPt p a
  have hiff : delPt p a ⟨b, hab.symm⟩ = ⟨b, hab.symm⟩ ↔ skipPt p a b = b := by
    simp [Subtype.ext_iff]
  simp only [hiff] at h2; omega

end PermOrbits

/-! ### Section 2: Combinatorial Maps and Basic Invariants -/

/-- A finite combinatorial map (rotation system) on a finite vertex type `V` and dart type `D`.
The involution `α` pairs opposite darts of each edge, `σ` cyclically orders darts leaving each
vertex `src d`, and `φ = σ * α` traces directed face boundaries. -/
structure CombMap (V : Type*) (D : Type*) [Fintype V] [Fintype D]
    [DecidableEq V] [DecidableEq D] where
  /-- Fixed-point-free edge-reversal involution on darts. -/
  α : Equiv.Perm D
  /-- `α` is an involution. -/
  α_invol : ∀ d, α (α d) = d
  /-- `α` has no fixed points. -/
  α_ne : ∀ d, α d ≠ d
  /-- Vertex rotation permutation cyclically ordering darts at each source vertex. -/
  σ : Equiv.Perm D
  /-- Source vertex of a dart. -/
  src : D → V
  /-- Vertex rotation preserves source vertices. -/
  src_σ : ∀ d, src (σ d) = src d
  /-- Vertex rotation acts transitively on the darts incident to each vertex. -/
  σ_trans : ∀ d₁ d₂, src d₁ = src d₂ → ∃ n : ℕ, (σ ^ n) d₁ = d₂

namespace CombMap

variable {V W D : Type*} [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D]

/-- Target vertex of a dart `d`, defined as `M.src (M.α d)`. -/
def tgt (M : CombMap V D) (d : D) : V := M.src (M.α d)

lemma src_α (M : CombMap V D) (d : D) : M.src (M.α d) = M.tgt d := rfl

@[simp]
lemma tgt_α (M : CombMap V D) (d : D) : M.tgt (M.α d) = M.src d := by
  simp [tgt, M.α_invol]

@[simp]
lemma α_symm (M : CombMap V D) : M.α.symm = M.α := by
  ext d; apply M.α.injective; simp [M.α_invol]

lemma src_σ_pow (M : CombMap V D) (n : ℕ) (d : D) : M.src ((M.σ ^ n) d) = M.src d := by
  simpa using apply_zpow_of_inv M.src M.σ M.src_σ n d

lemma sameCycle_σ_iff (M : CombMap V D) {d₁ d₂ : D} :
    M.σ.SameCycle d₁ d₂ ↔ M.src d₁ = M.src d₂ :=
  ⟨fun ⟨k, hk⟩ ↦ (apply_zpow_of_inv M.src M.σ M.src_σ k d₁).symm.trans (congrArg M.src hk),
   fun h ↦ let ⟨n, hn⟩ := M.σ_trans d₁ d₂ h; ⟨n, by simpa using hn⟩⟩

/-- Face-boundary permutation `φ = σ * α`: traces directed closed walks around faces. -/
def φ (M : CombMap V D) : Equiv.Perm D := M.σ * M.α

lemma φ_apply (M : CombMap V D) (d : D) : M.φ d = M.σ (M.α d) := rfl

@[simp]
lemma src_φ (M : CombMap V D) (d : D) : M.src (M.φ d) = M.tgt d := by
  simp [φ, M.src_σ, tgt]

@[simp]
lemma φ_α (M : CombMap V D) (d : D) : M.φ (M.α d) = M.σ d := by
  simp [φ, M.α_invol]

/-- Underlying simple graph of a combinatorial map `M`, ignoring loops and parallel edges. -/
def toSimpleGraph (M : CombMap V D) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ d : D, M.src d = u ∧ M.tgt d = v
  symm := ⟨fun _ _ ⟨hne, d, h1, h2⟩ ↦ ⟨hne.symm, M.α d, h2, by simp [h1]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
lemma toSimpleGraph_adj (M : CombMap V D) {u v : V} :
    M.toSimpleGraph.Adj u v ↔ u ≠ v ∧ ∃ d : D, M.src d = u ∧ M.tgt d = v := Iff.rfl

/-- Setoid pairing each dart `d` with its reverse `M.α d`. -/
def edgeSetoid (M : CombMap V D) : Setoid D where
  r d₁ d₂ := d₁ = d₂ ∨ d₁ = M.α d₂
  iseqv := ⟨fun _ ↦ Or.inl rfl,
    fun h ↦ h.elim (fun h ↦ Or.inl h.symm) (fun h ↦ Or.inr (by rw [h, M.α_invol])),
    fun h₁ h₂ ↦ by
      rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact Or.inr rfl
      · exact Or.inl (M.α_invol _)⟩

/-- Undirected edges of `M`, defined as `α`-orbits `{d, M.α d}`. -/
def Edge (M : CombMap V D) : Type _ := Quotient M.edgeSetoid

/-- Canonical projection sending a dart `d` to its underlying edge `{d, M.α d}`. -/
def edgeOf (M : CombMap V D) (d : D) : M.Edge := Quotient.mk M.edgeSetoid d

lemma edgeOf_def (M : CombMap V D) (d : D) : M.edgeOf d = Quotient.mk M.edgeSetoid d := rfl

@[simp]
lemma edgeOf_α (M : CombMap V D) (d : D) : M.edgeOf (M.α d) = M.edgeOf d :=
  Quotient.sound (Or.inr rfl)

lemma edgeOf_eq_iff (M : CombMap V D) {d₁ d₂ : D} :
    M.edgeOf d₁ = M.edgeOf d₂ ↔ d₁ = d₂ ∨ d₁ = M.α d₂ := Quotient.eq

lemma liftOn_edgeOf {α : Sort*} (M : CombMap V D) (f : D → α)
    (hf : ∀ d₁ d₂, M.edgeSetoid.r d₁ d₂ → f d₁ = f d₂) (d : D) :
    Quotient.liftOn (M.edgeOf d) f hf = f d := rfl

instance instDecidableRelEdgeSetoid (M : CombMap V D) :
    DecidableRel M.edgeSetoid.r := fun d₁ d₂ ↦ inferInstanceAs (Decidable (d₁ = d₂ ∨ d₁ = M.α d₂))

instance instDecidableEqEdge (M : CombMap V D) : DecidableEq M.Edge :=
  inferInstanceAs (DecidableEq (Quotient M.edgeSetoid))

instance instFintypeEdge (M : CombMap V D) : Fintype M.Edge :=
  inferInstanceAs (Fintype (Quotient M.edgeSetoid))

lemma card_edge_fiber (M : CombMap V D) (e : M.Edge) :
    Fintype.card {d : D // M.edgeOf d = e} = 2 := by
  obtain ⟨d, rfl⟩ := Quotient.exists_rep e
  change Fintype.card {x : D // M.edgeOf x = M.edgeOf d} = 2
  let f : Bool → {x : D // M.edgeOf x = M.edgeOf d} := fun b ↦
    if b then ⟨M.α d, M.edgeOf_α d⟩ else ⟨d, rfl⟩
  have hf : Function.Bijective f := ⟨fun b₁ b₂ h ↦ by
    cases b₁ <;> cases b₂ <;> simp only [f, Bool.false_eq_true, ↓reduceIte,
      Subtype.mk.injEq] at h ⊢
    · exact absurd h.symm (M.α_ne d)
    · exact absurd h (M.α_ne d),
    fun ⟨x, hx⟩ ↦ (M.edgeOf_eq_iff.mp hx).elim (fun h ↦ ⟨false, Subtype.ext h.symm⟩)
      (fun h ↦ ⟨true, Subtype.ext h.symm⟩)⟩
  rw [← Fintype.card_congr (Equiv.ofBijective f hf), Fintype.card_bool]

/-- Number of edges of `M` (`|D| / 2`). -/
def numEdges (_M : CombMap V D) : ℕ := Fintype.card D / 2

lemma two_mul_card_edge (M : CombMap V D) : 2 * Fintype.card M.Edge = Fintype.card D := by
  have h := Fintype.card_sigma (α := fun e : M.Edge ↦ {d : D // M.edgeOf d = e})
  have heq : (Σ e : M.Edge, {d : D // M.edgeOf d = e}) ≃ D :=
    ⟨fun p ↦ p.2.val, fun d ↦ ⟨M.edgeOf d, ⟨d, rfl⟩⟩, by rintro ⟨_, ⟨_, rfl⟩⟩; rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr heq] at h
  simp only [M.card_edge_fiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm] at h
  exact h.symm

lemma card_edge_eq_numEdges (M : CombMap V D) : Fintype.card M.Edge = M.numEdges := by
  unfold numEdges; have := M.two_mul_card_edge; omega

lemma two_mul_numEdges (M : CombMap V D) : 2 * M.numEdges = Fintype.card D := by
  rw [← M.card_edge_eq_numEdges, M.two_mul_card_edge]

/-- Faces of `M` (cycles of `M.φ`), excluding isolated vertices. -/
def Face (M : CombMap V D) : Type _ := Quotient (Equiv.Perm.SameCycle.setoid M.φ)

/-- Face containing dart `d`. -/
def faceOf (M : CombMap V D) (d : D) : M.Face :=
  Quotient.mk (Equiv.Perm.SameCycle.setoid M.φ) d

@[simp]
lemma faceOf_φ (M : CombMap V D) (d : D) : M.faceOf (M.φ d) = M.faceOf d :=
  Quotient.sound Equiv.Perm.SameCycle.rfl.apply_left

@[simp]
lemma faceOf_α_eq_faceOf_σ (M : CombMap V D) (d : D) :
    M.faceOf (M.α d) = M.faceOf (M.σ d) := by
  rw [← M.φ_α d, M.faceOf_φ]

/-- Number of isolated vertices (vertices with no incident darts). -/
def numIsolated (M : CombMap V D) : ℕ :=
  (Finset.univ.filter fun v : V ↦ ∀ d : D, M.src d ≠ v).card

lemma numIsolated_eq_zero_of_forall (M : CombMap V D) (h : ∀ v : V, ∃ d : D, M.src d = v) :
    M.numIsolated = 0 := by
  unfold numIsolated
  have hempty : (Finset.univ.filter fun v : V ↦ ∀ d : D, M.src d ≠ v) = ∅ := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_forall, not_not]; exact h v
  rw [hempty, Finset.card_empty]

/-- Total number of faces of `M`, counting one face per `φ`-orbit plus one per isolated vertex. -/
noncomputable def numFaces (M : CombMap V D) : ℕ :=
  cmPermOrb M.φ + M.numIsolated

lemma numFaces_eq_card_face (M : CombMap V D) [Fintype M.Face] (hiso : M.numIsolated = 0) :
    M.numFaces = Fintype.card M.Face := by
  rw [numFaces, hiso, add_zero, cmPermOrb]
  change Nat.card M.Face = Fintype.card M.Face
  exact Nat.card_eq_fintype_card

/-- Number of connected components of `M.toSimpleGraph`. -/
noncomputable def numComps (M : CombMap V D) : ℕ :=
  Nat.card M.toSimpleGraph.ConnectedComponent

lemma numComps_eq_card (M : CombMap V D) [Fintype M.toSimpleGraph.ConnectedComponent] :
    M.numComps = Fintype.card M.toSimpleGraph.ConnectedComponent :=
  Nat.card_eq_fintype_card

lemma one_le_numComps_of_nonempty (M : CombMap V D) [Nonempty V] : 1 ≤ M.numComps := by
  unfold numComps
  have _ : Finite M.toSimpleGraph.ConnectedComponent := Finite.of_surjective _ Quot.mk_surjective
  have _ : Nonempty M.toSimpleGraph.ConnectedComponent :=
    ⟨M.toSimpleGraph.connectedComponentMk (Classical.arbitrary V)⟩
  exact Nat.card_pos

lemma numComps_eq_one_of_connected (M : CombMap V D) (hconn : M.toSimpleGraph.Connected) :
    M.numComps = 1 := by
  unfold numComps
  have _ : Unique M.toSimpleGraph.ConnectedComponent :=
    ⟨⟨M.toSimpleGraph.connectedComponentMk hconn.nonempty.some⟩, fun c ↦
      ConnectedComponent.ind (fun a ↦ ConnectedComponent.eq.mpr (hconn.preconnected _ _)) c⟩
  exact Nat.card_unique

/-- Combinatorial Euler characteristic `V - E + F`. -/
noncomputable def eulerChar (M : CombMap V D) : ℤ :=
  (Fintype.card V : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ)

lemma eulerChar_def (M : CombMap V D) :
    M.eulerChar = (Fintype.card V : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ) := rfl

/-- A finite combinatorial map `M` is planar if `V - E + F = 2c`. -/
def IsPlanar (M : CombMap V D) : Prop :=
  M.eulerChar = 2 * (M.numComps : ℤ)

lemma isPlanar_iff (M : CombMap V D) :
    M.IsPlanar ↔ M.eulerChar = 2 * (M.numComps : ℤ) := Iff.rfl

/-- Transport a combinatorial map along a vertex bijection `e : V ≃ W`. -/
def reindexVert [Fintype W] [DecidableEq W] (M : CombMap V D) (e : V ≃ W) : CombMap W D where
  α := M.α
  α_invol := M.α_invol
  α_ne := M.α_ne
  σ := M.σ
  src := fun d ↦ e (M.src d)
  src_σ := fun d ↦ congrArg e (M.src_σ d)
  σ_trans := fun d₁ d₂ h ↦ M.σ_trans d₁ d₂ (e.injective h)

/-- Graph isomorphism between `M.toSimpleGraph` and `(M.reindexVert e).toSimpleGraph`. -/
def toSimpleGraphReindexIso [Fintype W] [DecidableEq W] (M : CombMap V D) (e : V ≃ W) :
    M.toSimpleGraph ≃g (M.reindexVert e).toSimpleGraph where
  toEquiv := e
  map_rel_iff' := by
    intro u v; simp only [toSimpleGraph_adj, reindexVert, tgt, ne_eq, EmbeddingLike.apply_eq_iff_eq]

lemma isPlanar_reindexVert [Fintype W] [DecidableEq W] (M : CombMap V D) (e : V ≃ W) :
    (M.reindexVert e).IsPlanar ↔ M.IsPlanar := by
  have hV : Fintype.card W = Fintype.card V := (Fintype.card_congr e).symm
  have hIso : (M.reindexVert e).numIsolated = M.numIsolated := by
    unfold numIsolated
    refine Finset.card_bij (fun w _ ↦ e.symm w) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ e.symm.injective h)
      (fun v hv ↦ ⟨e v, ?_, e.symm_apply_apply v⟩)
    · rw [Finset.mem_filter] at hw ⊢
      refine ⟨Finset.mem_univ _, fun d h ↦ hw.2 d ?_⟩
      change e (M.src d) = w; rw [h, e.apply_symm_apply]
    · rw [Finset.mem_filter] at hv ⊢
      exact ⟨Finset.mem_univ _, fun d h ↦ hv.2 d (e.injective h)⟩
  have hF : (M.reindexVert e).numFaces = M.numFaces := by
    change cmPermOrb M.φ + (M.reindexVert e).numIsolated = cmPermOrb M.φ + M.numIsolated
    rw [hIso]
  have hC : (M.reindexVert e).numComps = M.numComps := by
    unfold numComps
    let iso := M.toSimpleGraphReindexIso e
    refine (Nat.card_congr (Equiv.ofBijective (ConnectedComponent.map iso.toHom) ⟨?_, ?_⟩)).symm
    · intro c₁ c₂ hEq
      refine ConnectedComponent.ind₂ (fun u v hEq ↦ ?_) c₁ c₂ hEq
      rw [ConnectedComponent.map_mk, ConnectedComponent.map_mk, ConnectedComponent.eq] at hEq
      simpa [iso] using ConnectedComponent.eq.mpr (hEq.map iso.symm.toHom)
    · intro c
      refine ConnectedComponent.ind (fun w ↦
        ⟨M.toSimpleGraph.connectedComponentMk (e.symm w), ?_⟩) c
      rw [ConnectedComponent.map_mk, ConnectedComponent.eq]
      have hw : iso.toHom (e.symm w) = w := e.apply_symm_apply w
      rw [hw]
  simp only [IsPlanar, eulerChar, numEdges, hV, hF, hC]

/-! ### Section 3: Map Operations (`deleteEdge`, `contractEdge`, `deleteIsoVertex`) -/

lemma src_skipPt_of_inv {X' W' : Type*} [DecidableEq X'] (f : X' → W')
    (p : Equiv.Perm X') (hp : ∀ x, f (p x) = f x) (a x : X') :
    f (skipPt p a x) = f x := by
  by_cases hx : x = a
  · subst hx; rw [skipPt_self]
  · rw [skipPt_apply_of_ne p hx]; split_ifs with h
    · rw [hp a, ← h, hp x]
    · exact hp x

lemma α_mem_del (M : CombMap V D) {d x : D} :
    (M.α x ≠ d ∧ M.α x ≠ M.α d) ↔ (x ≠ d ∧ x ≠ M.α d) :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h2 (by rw [h]), fun h ↦ h1 (by rw [h, M.α_invol])⟩,
   fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h2 (by rw [← h, M.α_invol]), fun h ↦ h1 (M.α.injective h)⟩⟩

private lemma swap_mul_α_comm (M : CombMap V D) (d : D) :
    Equiv.swap d (M.α d) * M.α = M.α * Equiv.swap d (M.α d) := by
  ext x; simp only [Equiv.Perm.mul_apply]
  by_cases h1 : x = d
  · subst h1; simp [M.α_invol]
  · by_cases h2 : x = M.α d
    · subst h2; simp [M.α_invol]
    · have hm := M.α_mem_del.mpr ⟨h1, h2⟩
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne hm.1 hm.2]

/-- Delete the edge `{d, M.α d}` from `M`, keeping all vertices and skipping `d, M.α d` in `σ`. -/
def deleteEdge (M : CombMap V D) (d : D) :
    CombMap V {x : D // x ≠ d ∧ x ≠ M.α d} where
  α := M.α.subtypePerm fun _ ↦ M.α_mem_del
  α_invol := fun x ↦ Subtype.ext (M.α_invol x.val)
  α_ne := fun x h ↦ M.α_ne x.val (congrArg Subtype.val h)
  σ := delTwo M.σ (M.α_ne d).symm
  src := fun x ↦ M.src x.val
  src_σ := fun x ↦ src_skipPt_of_inv M.src (skipPt M.σ d)
    (fun y ↦ src_skipPt_of_inv M.src M.σ M.src_σ d y) (M.α d) x.val
  σ_trans := fun x y h ↦
    ((sameCycle_delTwo_iff M.σ (M.α_ne d).symm x y).mpr (M.sameCycle_σ_iff.mpr h)).exists_nat_pow_eq

lemma toSimpleGraph_deleteEdge_le (M : CombMap V D) (d : D) :
    (M.deleteEdge d).toSimpleGraph ≤ M.toSimpleGraph :=
  fun _ _ ⟨hne, x, h1, h2⟩ ↦ ⟨hne, x.val, h1, h2⟩

lemma numEdges_deleteEdge (M : CombMap V D) (d : D) :
    (M.deleteEdge d).numEdges + 1 = M.numEdges := by
  have hcard : Fintype.card {x : D // x ≠ d ∧ x ≠ M.α d} + 2 = Fintype.card D := by
    have hsub : (Finset.univ.filter fun x : D ↦ x ≠ d ∧ x ≠ M.α d) =
        Finset.univ \ {d, M.α d} := by ext x; simp [Finset.mem_sdiff]
    have hle : ({d, M.α d} : Finset D).card ≤ (Finset.univ : Finset D).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [Finset.card_pair (M.α_ne d).symm, Finset.card_univ] at hle
    rw [Fintype.card_subtype, hsub, Finset.card_sdiff, Finset.inter_univ,
      Finset.card_pair (M.α_ne d).symm, Finset.card_univ]
    omega
  have h1 := (M.deleteEdge d).two_mul_numEdges
  have h2 := M.two_mul_numEdges
  omega

private lemma φ_deleteEdge_eq (M : CombMap V D) (d : D) :
    (M.deleteEdge d).φ = delTwo (M.φ * Equiv.swap d (M.α d)) (M.α_ne d).symm := by
  let α₂ := Equiv.swap d (M.α d) * M.α
  have hα₂_d : α₂ d = d := by simp [α₂]
  have hα₂_αd : α₂ (M.α d) = M.α d := by simp [α₂, M.α_invol]
  have hσα₂ : M.σ * α₂ = M.φ * Equiv.swap d (M.α d) := by
    rw [show α₂ = M.α * Equiv.swap d (M.α d) from M.swap_mul_α_comm d]; simp [φ, mul_assoc]
  ext x
  change skipTwo M.σ d (M.α d) (M.α x.val) = skipTwo (M.φ * Equiv.swap d (M.α d)) d (M.α d) x.val
  have hx : α₂ x.val = M.α x.val := by
    have hm := M.α_mem_del.mpr x.property; exact Equiv.swap_apply_of_ne_of_ne hm.1 hm.2
  rw [← hx, ← Equiv.Perm.mul_apply, skipTwo_mul_of_fixed M.σ α₂ hα₂_d hα₂_αd, hσα₂]

private lemma numIsolated_deleteEdge (M : CombMap V D) (d : D) :
    (M.deleteEdge d).numIsolated = M.numIsolated +
      (if M.σ d = d then 1 else 0) +
      (if skipPt M.σ d (M.α d) = M.α d then 1 else 0) := by
  let I := Finset.univ.filter fun v : V ↦ ∀ x : D, M.src x ≠ v
  let I' := Finset.univ.filter fun v : V ↦ ∀ x : {z : D // z ≠ d ∧ z ≠ M.α d}, M.src x.val ≠ v
  have hsub : I ⊆ I' := fun v hv ↦ by
    rw [Finset.mem_filter] at hv ⊢; exact ⟨Finset.mem_univ _, fun x ↦ hv.2 x.val⟩
  have hfix_d : M.σ d = d ↔ ∀ x : D, M.src x = M.src d → x = d :=
    ⟨fun h x hx ↦ ((M.sameCycle_σ_iff.mpr hx.symm).eq_of_left h).symm,
     fun h ↦ h (M.σ d) (M.src_σ d)⟩
  have hfix_αd : skipPt M.σ d (M.α d) = M.α d ↔
      ∀ x : D, x ≠ d → M.src x = M.src (M.α d) → x = M.α d :=
    ⟨fun h x hxd hx ↦ (congrArg Subtype.val (((sameCycle_delPt_iff M.σ d ⟨M.α d, M.α_ne d⟩
       ⟨x, hxd⟩).mpr (M.sameCycle_σ_iff.mpr hx.symm)).eq_of_left (Subtype.ext h))).symm,
     fun h ↦ h _ (fun h' ↦ M.α_ne d ((skipPt M.σ d).injective (h'.trans (skipPt_self M.σ d).symm)))
       (src_skipPt_of_inv M.src M.σ M.src_σ d (M.α d))⟩
  let S₁ : Finset V := if M.σ d = d then {M.src d} else ∅
  let S₂ : Finset V := if skipPt M.σ d (M.α d) = M.α d then {M.src (M.α d)} else ∅
  have hsdiff : I' \ I = S₁ ∪ S₂ := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_union, I, I', S₁, S₂, Finset.mem_filter,
      Finset.mem_univ, true_and, not_forall, not_not]
    constructor
    · rintro ⟨hv', x, hx⟩
      by_cases hx1 : x = d
      · have hvd : v = M.src d := hx1 ▸ hx.symm
        by_cases hσd : M.σ d = d
        · left; simp [hσd, hvd]
        · right
          have hαsrc : M.src (M.α d) = M.src d := by
            by_contra hneq
            exact hv' ⟨M.σ d, hσd, fun h ↦ hneq (by rw [← h, M.src_σ])⟩
              ((M.src_σ d).trans hvd.symm)
          have hfix2 : skipPt M.σ d (M.α d) = M.α d := hfix_αd.mpr fun y hyd hy ↦ by
            by_contra hyα; exact hv' ⟨y, hyd, hyα⟩ (hy.trans (hαsrc.trans hvd.symm))
          simp [hfix2, hαsrc, hvd]
      · have hx2 : x = M.α d := by by_contra hx2; exact hv' ⟨x, hx1, hx2⟩ hx
        have hvα : v = M.src (M.α d) := hx2 ▸ hx.symm
        have hfix2 : skipPt M.σ d (M.α d) = M.α d := hfix_αd.mpr fun y hyd hy ↦ by
          by_contra hyα; exact hv' ⟨y, hyd, hyα⟩ (hy.trans hvα.symm)
        right; simp [hfix2, hvα]
    · rintro (h1 | h2)
      · split_ifs at h1 with hσd
        · rw [Finset.mem_singleton] at h1; subst h1
          exact ⟨fun y hy ↦ y.property.1 (hfix_d.mp hσd y.val hy), d, rfl⟩
        · simp at h1
      · split_ifs at h2 with hσ2
        · rw [Finset.mem_singleton] at h2; subst h2
          exact ⟨fun y hy ↦ y.property.2 (hfix_αd.mp hσ2 y.val y.property.1 hy), M.α d, rfl⟩
        · simp at h2
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun v hv1 hv2 ↦ by
    dsimp only [S₁, S₂] at hv1 hv2
    split_ifs at hv1 with h1
    · split_ifs at hv2 with h2
      · rw [Finset.mem_singleton] at hv1 hv2
        exact M.α_ne d (hfix_d.mp h1 (M.α d) (hv2.symm.trans hv1))
      · simp at hv2
    · simp at hv1
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  rw [hsdiff, Finset.card_union_of_disjoint hdisj] at hcard
  have hS1 : S₁.card = if M.σ d = d then 1 else 0 := by dsimp only [S₁]; split_ifs <;> simp
  have hS2 : S₂.card = if skipPt M.σ d (M.α d) = M.α d then 1 else 0 := by
    dsimp only [S₂]; split_ifs <;> simp
  change I'.card = I.card + _ + _; omega

private lemma numFaces_deleteEdge_eq (M : CombMap V D) (d : D) :
    (M.deleteEdge d).numFaces =
      cmPermOrb (M.φ * Equiv.swap d (M.α d)) + M.numIsolated := by
  let ψ := M.φ * Equiv.swap d (M.α d)
  let α₂ := Equiv.swap d (M.α d) * M.α
  have hα₂_d : α₂ d = d := by simp [α₂]
  have hα₂_αd : α₂ (M.α d) = M.α d := by simp [α₂, M.α_invol]
  have hψ : ψ = M.σ * α₂ := by
    rw [show α₂ = M.α * Equiv.swap d (M.α d) from M.swap_mul_α_comm d]; simp [ψ, φ, mul_assoc]
  have hψd : ψ d = M.σ d := by rw [hψ, Equiv.Perm.mul_apply, hα₂_d]
  have hψαd : skipPt ψ d (M.α d) = skipPt M.σ d (M.α d) := by
    rw [hψ, ← skipPt_mul_of_fixed M.σ α₂ hα₂_d, Equiv.Perm.mul_apply, hα₂_αd]
  have horb := permOrbitCount_delTwo ψ (M.α_ne d).symm
  rw [← M.φ_deleteEdge_eq d, hψd, hψαd] at horb
  have hiso := M.numIsolated_deleteEdge d
  unfold numFaces
  change cmPermOrb (M.deleteEdge d).φ + (M.deleteEdge d).numIsolated =
    cmPermOrb ψ + M.numIsolated
  omega

lemma numFaces_deleteEdge_of_sameCycle (M : CombMap V D) {d : D}
    (hsc : M.φ.SameCycle d (M.α d)) : (M.deleteEdge d).numFaces = M.numFaces + 1 := by
  rw [M.numFaces_deleteEdge_eq d, permOrbitCount_mul_comm,
    cmPermOrb_swap_sameCyc M.φ (M.α_ne d).symm hsc]
  unfold numFaces; omega

lemma numFaces_deleteEdge_of_not_sameCycle (M : CombMap V D) {d : D}
    (hnsc : ¬ M.φ.SameCycle d (M.α d)) : (M.deleteEdge d).numFaces + 1 = M.numFaces := by
  have h := cmPermOrb_swap_not_sameCyc M.φ (M.α_ne d).symm hnsc
  rw [M.numFaces_deleteEdge_eq d, permOrbitCount_mul_comm]; unfold numFaces; omega

lemma sameCycle_α_of_not_reachable_deleteEdge (M : CombMap V D) {d : D}
    (hnr : ¬ (M.deleteEdge d).toSimpleGraph.Reachable (M.src d) (M.tgt d)) :
    M.φ.SameCycle d (M.α d) := by
  classical
  let S : Set V := {w | (M.deleteEdge d).toSimpleGraph.Reachable (M.src d) w}
  have hsrc : M.src d ∈ S := Reachable.refl _
  have hpres : ∀ y : D, y ≠ d → y ≠ M.α d → (M.src y ∈ S ↔ M.tgt y ∈ S) := fun y hy1 hy2 ↦ by
    by_cases heq : M.src y = M.tgt y
    · rw [heq]
    · have hadj : (M.deleteEdge d).toSimpleGraph.Adj (M.src y) (M.tgt y) :=
        ⟨heq, ⟨y, hy1, hy2⟩, rfl, rfl⟩
      exact ⟨fun h ↦ h.trans hadj.reachable, fun h ↦ h.trans hadj.symm.reachable⟩
  have hex : ∃ n : ℕ, 0 < n ∧ M.src ((M.φ ^ n) d) ∈ S :=
    ⟨orderOf M.φ, orderOf_pos M.φ, by
      rw [pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]; exact hsrc⟩
  let n := Nat.find hex
  have hn : 0 < n ∧ M.src ((M.φ ^ n) d) ∈ S := Nat.find_spec hex
  have hn1 : n ≠ 1 := fun h1 ↦ hnr (by have h := hn.2; rwa [h1, pow_one, M.src_φ] at h)
  let y := (M.φ ^ (n - 1)) d
  have hy_not : M.src y ∉ S := fun h ↦ Nat.find_min hex (by omega : n - 1 < n) ⟨by omega, h⟩
  have hy_tgt : M.tgt y ∈ S := by
    rw [← M.src_φ]
    have hEq : M.φ y = (M.φ ^ n) d := by
      dsimp only [y]; rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hn.1]
    rw [hEq]; exact hn.2
  have hy_eq : y = M.α d := by
    by_contra hyα
    exact hy_not ((hpres y (fun h ↦ hy_not (h ▸ hsrc)) hyα).mpr hy_tgt)
  exact ⟨((n - 1 : ℕ) : ℤ), by rw [zpow_natCast]; exact hy_eq⟩

private lemma numComps_deleteEdge_of_reachable (M : CombMap V D) {d : D}
    (hr : (M.deleteEdge d).toSimpleGraph.Reachable (M.src d) (M.tgt d)) :
    (M.deleteEdge d).numComps = M.numComps := by
  have hiff : ∀ x y : V, (M.deleteEdge d).toSimpleGraph.Reachable x y ↔
      M.toSimpleGraph.Reachable x y := by
    intro x y
    constructor
    · exact fun h ↦ h.map (Hom.ofLE (M.toSimpleGraph_deleteEdge_le d))
    · rintro ⟨w⟩
      induction w with
      | nil => exact Reachable.refl _
      | @cons a b c hadj _ ih =>
        refine Reachable.trans ?_ ih
        rcases hadj with ⟨hne, e, rfl, rfl⟩
        by_cases h1 : e = d
        · subst h1; exact hr
        · by_cases h2 : e = M.α d
          · subst h2; change (M.deleteEdge d).toSimpleGraph.Reachable (M.tgt d) (M.tgt (M.α d))
            rw [M.tgt_α]; exact hr.symm
          · exact (show (M.deleteEdge d).toSimpleGraph.Adj (M.src e) (M.tgt e) from
              ⟨hne, ⟨e, h1, h2⟩, rfl, rfl⟩).reachable
  unfold numComps
  refine Nat.card_congr (Equiv.ofBijective
    (ConnectedComponent.map (Hom.ofLE (M.toSimpleGraph_deleteEdge_le d))) ⟨?_, ?_⟩)
  · intro c₁ c₂ hEq
    refine ConnectedComponent.ind₂ (fun u v hEq ↦ ?_) c₁ c₂ hEq
    rw [ConnectedComponent.map_mk, ConnectedComponent.map_mk, ConnectedComponent.eq] at hEq
    exact ConnectedComponent.eq.mpr ((hiff u v).mpr hEq)
  · intro c
    exact ConnectedComponent.ind
      (fun u ↦ ⟨(M.deleteEdge d).toSimpleGraph.connectedComponentMk u, rfl⟩) c

private lemma numComps_deleteEdge_le (M : CombMap V D) (d : D) :
    (M.deleteEdge d).numComps ≤ M.numComps + 1 := by
  classical
  let G := M.toSimpleGraph; let G' := (M.deleteEdge d).toSimpleGraph
  by_cases hr : G'.Reachable (M.src d) (M.tgt d)
  · rw [M.numComps_deleteEdge_of_reachable hr]; omega
  · have hduv : G.Reachable (M.src d) (M.tgt d) :=
      (show G.Adj (M.src d) (M.tgt d) from
        ⟨fun h ↦ hr (h ▸ Reachable.refl _), d, rfl, rfl⟩).reachable
    have hchar : ∀ x y : V, G.Reachable x y →
        G'.Reachable x y ∨ (G'.Reachable x (M.src d) ∧ G'.Reachable (M.tgt d) y) ∨
        (G'.Reachable x (M.tgt d) ∧ G'.Reachable (M.src d) y) := by
      intro x y hxy
      rcases hxy with ⟨w⟩
      induction w with
      | nil => exact Or.inl (Reachable.refl _)
      | @cons a b c hadj _ ih =>
        have hab : G'.Reachable a b ∨ (G'.Reachable a (M.src d) ∧ G'.Reachable (M.tgt d) b) ∨
            (G'.Reachable a (M.tgt d) ∧ G'.Reachable (M.src d) b) := by
          rcases hadj with ⟨hne, e, rfl, rfl⟩
          by_cases h1 : e = d
          · subst h1; exact Or.inr (Or.inl ⟨Reachable.refl _, Reachable.refl _⟩)
          · by_cases h2 : e = M.α d
            · subst h2; exact Or.inr (Or.inr ⟨Reachable.refl _, by rw [M.tgt_α]⟩)
            · exact Or.inl (show G'.Adj (M.src e) (M.tgt e) from
                ⟨hne, ⟨e, h1, h2⟩, rfl, rfl⟩).reachable
        rcases hab with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases ih with h3 | ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact Or.inl (h1.trans h3)
        · exact Or.inr (Or.inl ⟨h1.trans h3, h4⟩)
        · exact Or.inr (Or.inr ⟨h1.trans h3, h4⟩)
        · exact Or.inr (Or.inl ⟨h1, h2.trans h3⟩)
        · exact absurd (h3.symm.trans h2.symm) hr
        · exact Or.inl (h1.trans h4)
        · exact Or.inr (Or.inr ⟨h1, h2.trans h3⟩)
        · exact Or.inl (h1.trans h4)
        · exact absurd (h2.trans h3) hr
    let f := ConnectedComponent.map (Hom.ofLE (M.toSimpleGraph_deleteEdge_le d))
    let cu := G'.connectedComponentMk (M.src d)
    let cv := G'.connectedComponentMk (M.tgt d)
    let g : G'.ConnectedComponent → Option G.ConnectedComponent :=
      fun c ↦ if c = cv then none else some (f c)
    have hcu_ne : cu ≠ cv := fun h ↦ hr (ConnectedComponent.eq.mp h)
    have hg_bij : Function.Bijective g := by
      constructor
      · intro c₁ c₂ hEq; dsimp only [g] at hEq
        by_cases h1 : c₁ = cv <;> by_cases h2 : c₂ = cv <;> simp only [h1, h2, ↓reduceIte] at hEq
        · exact h1.trans h2.symm
        · simp at hEq
        · simp at hEq
        · have hf : f c₁ = f c₂ := Option.some.inj hEq
          refine ConnectedComponent.ind₂ (fun u v hf h1 h2 ↦ ?_) c₁ c₂ hf h1 h2
          have hG : G.Reachable u v := by
            change ConnectedComponent.map _ (G'.connectedComponentMk u) =
              ConnectedComponent.map _ (G'.connectedComponentMk v) at hf
            rw [ConnectedComponent.map_mk, ConnectedComponent.map_mk, ConnectedComponent.eq] at hf
            exact hf
          rcases hchar u v hG with h | ⟨_, hv⟩ | ⟨hu, _⟩
          · exact ConnectedComponent.eq.mpr h
          · exact absurd (ConnectedComponent.eq.mpr hv.symm) h2
          · exact absurd (ConnectedComponent.eq.mpr hu) h1
      · rintro (rfl | c)
        · exact ⟨cv, by simp [g]⟩
        · refine ConnectedComponent.ind (fun w ↦ ?_) c
          by_cases hw : G'.connectedComponentMk w = cv
          · refine ⟨cu, ?_⟩
            simp only [g, hcu_ne, ↓reduceIte, Option.some.injEq]
            have hw' : G'.Reachable w (M.tgt d) := ConnectedComponent.eq.mp hw
            exact ConnectedComponent.eq.mpr
              (hduv.trans (hw'.symm.map (Hom.ofLE (M.toSimpleGraph_deleteEdge_le d))))
          · refine ⟨G'.connectedComponentMk w, ?_⟩
            simp only [g, hw, ↓reduceIte, f]
            rfl
    have _ : Finite G.ConnectedComponent := Finite.of_surjective _ Quot.mk_surjective
    have hcard : (M.deleteEdge d).numComps = M.numComps + 1 := by
      unfold numComps; rw [Nat.card_congr (Equiv.ofBijective g hg_bij), natCard_option_eq]
    omega

/-- Deleting an edge can never increase the genus defect `2c - χ`. -/
theorem two_mul_numComps_sub_eulerChar_deleteEdge_le (M : CombMap V D) (d : D) :
    2 * ((M.deleteEdge d).numComps : ℤ) - (M.deleteEdge d).eulerChar ≤
      2 * (M.numComps : ℤ) - M.eulerChar := by
  have hE := M.numEdges_deleteEdge d
  by_cases hsc : M.φ.SameCycle d (M.α d)
  · have hF := M.numFaces_deleteEdge_of_sameCycle hsc
    have hC := M.numComps_deleteEdge_le d
    unfold eulerChar; omega
  · have hF := M.numFaces_deleteEdge_of_not_sameCycle hsc
    have hr : (M.deleteEdge d).toSimpleGraph.Reachable (M.src d) (M.tgt d) :=
      by_contra fun hnr ↦ hsc (M.sameCycle_α_of_not_reachable_deleteEdge hnr)
    have hC := M.numComps_deleteEdge_of_reachable hr
    unfold eulerChar; omega

/-- Euler's inequality for every finite combinatorial map: `V - E + F ≤ 2c`. -/
theorem eulerChar_le (M : CombMap V D) : M.eulerChar ≤ 2 * (M.numComps : ℤ) := by
  suffices h : ∀ (n : ℕ) {D' : Type _} [Fintype D'] [DecidableEq D'] (N : CombMap V D'),
      N.numEdges = n → N.eulerChar ≤ 2 * (N.numComps : ℤ) from h M.numEdges M rfl
  intro n; induction n with
  | zero =>
    intro D' _ _ N hE
    have hcardD : Fintype.card D' = 0 := by have := N.two_mul_numEdges; omega
    have _ : IsEmpty D' := Fintype.card_eq_zero_iff.mp hcardD
    have horb : cmPermOrb N.φ = 0 := permOrbitCount_of_isEmpty N.φ
    have hiso : N.numIsolated = Fintype.card V := by
      unfold numIsolated
      have h : (Finset.univ.filter fun v : V ↦ ∀ d : D', N.src d ≠ v) = Finset.univ := by
        ext v; simp
      rw [h, Finset.card_univ]
    have hF : N.numFaces = Fintype.card V := by simp [numFaces, horb, hiso]
    have hC : N.numComps = Fintype.card V := by
      unfold numComps
      have hbij : Function.Bijective N.toSimpleGraph.connectedComponentMk :=
        ⟨fun u v h ↦ by
          obtain ⟨w⟩ := ConnectedComponent.eq.mp h
          cases w with
          | nil => rfl
          | cons hadj _ => exact isEmptyElim hadj.2.choose,
         Quot.mk_surjective⟩
      rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card]
    unfold eulerChar; omega
  | succ n ih =>
    intro D' _ _ N hE
    have hpos : 0 < Fintype.card D' := by have := N.two_mul_numEdges; omega
    obtain ⟨d⟩ := Fintype.card_pos_iff.mp hpos
    have h1 := ih (N.deleteEdge d) (by have := N.numEdges_deleteEdge d; omega)
    have h2 := N.two_mul_numComps_sub_eulerChar_deleteEdge_le d
    omega

/-- Planarity of a combinatorial map is preserved under edge deletion. -/
theorem isPlanar_deleteEdge (M : CombMap V D) (hM : M.IsPlanar) (d : D) :
    (M.deleteEdge d).IsPlanar := by
  have h1 := (M.deleteEdge d).eulerChar_le
  have h2 := M.two_mul_numComps_sub_eulerChar_deleteEdge_le d
  rw [isPlanar_iff] at hM ⊢; omega

/-- Vertex projection collapsing `M.tgt d` into `M.src d` for non-loop edge contraction. -/
def contractVert (M : CombMap V D) (d : D) (hne : M.src d ≠ M.tgt d) (w : V) :
    {v : V // v ≠ M.tgt d} :=
  if h : w = M.tgt d then ⟨M.src d, hne⟩ else ⟨w, h⟩

lemma contractVert_tgt (M : CombMap V D) (d : D) (hne : M.src d ≠ M.tgt d) :
    M.contractVert d hne (M.tgt d) = ⟨M.src d, hne⟩ := by
  simp [contractVert]

lemma contractVert_of_ne (M : CombMap V D) (d : D) (hne : M.src d ≠ M.tgt d) {w : V}
    (hw : w ≠ M.tgt d) : M.contractVert d hne w = ⟨w, hw⟩ := by
  simp [contractVert, hw]

lemma contractVert_src (M : CombMap V D) (d : D) (hne : M.src d ≠ M.tgt d) :
    M.contractVert d hne (M.src d) = ⟨M.src d, hne⟩ :=
  M.contractVert_of_ne d hne hne

lemma sameCycle_contract_τ (M : CombMap V D) (d : D) (hne : M.src d ≠ M.tgt d) :
    ∀ x y : D, (M.σ * Equiv.swap d (M.α d)).SameCycle x y ↔
      M.contractVert d hne (M.src x) = M.contractVert d hne (M.src y) := by
  let τ := M.σ * Equiv.swap d (M.α d)
  have hinv : ∀ z, M.contractVert d hne (M.src (τ z)) = M.contractVert d hne (M.src z) := fun z ↦ by
    dsimp only [τ, Equiv.Perm.mul_apply]
    by_cases h1 : z = d
    · rw [h1, Equiv.swap_apply_left, M.src_σ]
      change M.contractVert d hne (M.tgt d) = M.contractVert d hne (M.src d)
      simp [contractVert, hne]
    · by_cases h2 : z = M.α d
      · rw [h2, Equiv.swap_apply_right, M.src_σ]
        change M.contractVert d hne (M.src d) = M.contractVert d hne (M.tgt d)
        simp [contractVert, hne]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, M.src_σ]
  have hreach_from : ∀ a b z : D, M.src a ≠ M.src b → M.src z = M.src b →
      (M.σ * Equiv.swap a b).SameCycle a z := fun a b z hab hz ↦ by
    classical
    have hex : ∃ n : ℕ, 0 < n ∧ (M.σ ^ n) b = z := by
      obtain ⟨n, hn⟩ := M.σ_trans b z hz.symm
      cases n with
      | zero => exact ⟨orderOf M.σ, orderOf_pos M.σ, by
          rw [pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]; simpa using hn⟩
      | succ m => exact ⟨m + 1, Nat.succ_pos m, hn⟩
    let k := Nat.find hex
    have hk : 0 < k ∧ (M.σ ^ k) b = z := Nat.find_spec hex
    have hstep : ∀ i : ℕ, 1 ≤ i → i ≤ k → ((M.σ * Equiv.swap a b) ^ i) a = (M.σ ^ i) b := fun i ↦ by
      induction i with
      | zero => intro h0; omega
      | succ i ih =>
        intro _ hik
        cases i with
        | zero => simp [Equiv.Perm.mul_apply]
        | succ m =>
          rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega) (by omega)]
          have hna : (M.σ ^ (m + 1)) b ≠ a := fun h ↦ hab (by rw [← h, M.src_σ_pow])
          have hnb : (M.σ ^ (m + 1)) b ≠ b := fun h ↦ by
            have hsub : (M.σ ^ (k - (m + 1))) b = z := by
              calc (M.σ ^ (k - (m + 1))) b = (M.σ ^ (k - (m + 1))) ((M.σ ^ (m + 1)) b) := by rw [h]
                _ = (M.σ ^ (k - (m + 1) + (m + 1))) b := by rw [← Equiv.Perm.mul_apply, ← pow_add]
                _ = z := by rw [Nat.sub_add_cancel (by omega)]; exact hk.2
            exact Nat.find_min hex (by omega : k - (m + 1) < k) ⟨by omega, hsub⟩
          change M.σ (Equiv.swap a b ((M.σ ^ (m + 1)) b)) = (M.σ ^ (m + 1 + 1)) b
          rw [Equiv.swap_apply_of_ne_of_ne hna hnb, ← Equiv.Perm.mul_apply, ← pow_succ']
    exact ⟨k, by simpa [hk.2] using hstep k hk.1 le_rfl⟩
  intro x y
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hEq ↦ ?_⟩
  · exact (apply_zpow_of_inv (fun z ↦ M.contractVert d hne (M.src z)) τ hinv k x).symm.trans
      (congrArg (fun z ↦ M.contractVert d hne (M.src z)) hk)
  by_cases hxu : M.src x = M.src d ∨ M.src x = M.tgt d
  · have hyu : M.src y = M.src d ∨ M.src y = M.tgt d := by
      have hx' : M.contractVert d hne (M.src x) = ⟨M.src d, hne⟩ := by
        rcases hxu with h | h <;> simp [contractVert, h, hne]
      rw [hx'] at hEq
      by_cases hy : M.src y = M.tgt d
      · exact Or.inr hy
      · left
        have hy' : M.contractVert d hne (M.src y) = ⟨M.src y, hy⟩ := by simp [contractVert, hy]
        rw [hy'] at hEq; exact (congrArg Subtype.val hEq).symm
    have hdα : τ.SameCycle d (M.α d) := hreach_from d (M.α d) (M.α d) hne rfl
    have hmem : ∀ z : D, (M.src z = M.src d ∨ M.src z = M.tgt d) → τ.SameCycle d z := by
      rintro z (hz | hz)
      · have h1 := hreach_from (M.α d) d z hne.symm hz; rw [Equiv.swap_comm] at h1
        exact hdα.trans h1
      · exact hreach_from d (M.α d) z hne hz
    exact (hmem x hxu).symm.trans (hmem y hyu)
  · rcases not_or.mp hxu with ⟨hxu1, hxu2⟩
    have hx' : M.contractVert d hne (M.src x) = ⟨M.src x, hxu2⟩ := by simp [contractVert, hxu2]
    have hy2 : M.src y ≠ M.tgt d := fun hy ↦ by
      have : M.contractVert d hne (M.src y) = ⟨M.src d, hne⟩ := by simp [contractVert, hy]
      rw [hx', this] at hEq; exact hxu1 (congrArg Subtype.val hEq)
    have hsrc : M.src x = M.src y := by
      have hy' : M.contractVert d hne (M.src y) = ⟨M.src y, hy2⟩ := by simp [contractVert, hy2]
      rw [hx', hy'] at hEq; exact congrArg Subtype.val hEq
    obtain ⟨n, hn⟩ := M.σ_trans x y hsrc
    have hpow : ∀ m : ℕ, (τ ^ m) x = (M.σ ^ m) x := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih, pow_succ', Equiv.Perm.mul_apply]
        have h1 : (M.σ ^ m) x ≠ d := fun h ↦ hxu1 (by rw [← h, M.src_σ_pow])
        have h2 : (M.σ ^ m) x ≠ M.α d := fun h ↦ hxu2 (by
          change M.src x = M.src (M.α d); rw [← h, M.src_σ_pow])
        change M.σ (Equiv.swap d (M.α d) ((M.σ ^ m) x)) = M.σ ((M.σ ^ m) x)
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    exact ⟨n, by simpa [hn] using hpow n⟩

/-- Contract a non-loop edge `{d, M.α d}` (`M.src d ≠ M.tgt d`), merging `M.tgt d` into `M.src d`
and splicing the two vertex rotation cycles together. -/
def contractEdge (M : CombMap V D) (d : D) (hne : M.src d ≠ M.tgt d) :
    CombMap {v : V // v ≠ M.tgt d} {x : D // x ≠ d ∧ x ≠ M.α d} where
  α := M.α.subtypePerm fun _ ↦ M.α_mem_del
  α_invol := fun x ↦ Subtype.ext (M.α_invol x.val)
  α_ne := fun x h ↦ M.α_ne x.val (congrArg Subtype.val h)
  σ := delTwo (M.σ * Equiv.swap d (M.α d)) (M.α_ne d).symm
  src := fun x ↦ M.contractVert d hne (M.src x.val)
  src_σ := fun x ↦ by
    let τ := M.σ * Equiv.swap d (M.α d)
    have hinv : ∀ z, M.contractVert d hne (M.src (τ z)) = M.contractVert d hne (M.src z) := fun z ↦
      ((M.sameCycle_contract_τ d hne z (τ z)).mp Equiv.Perm.SameCycle.rfl.apply_right).symm
    exact src_skipPt_of_inv (fun z ↦ M.contractVert d hne (M.src z)) (skipPt τ d)
      (fun y ↦ src_skipPt_of_inv (fun z ↦ M.contractVert d hne (M.src z)) τ hinv d y) (M.α d) x.val
  σ_trans := fun x y h ↦
    ((sameCycle_delTwo_iff _ (M.α_ne d).symm x y).mpr
      ((M.sameCycle_contract_τ d hne x.val y.val).mpr h)).exists_nat_pow_eq

lemma numEdges_contractEdge (M : CombMap V D) (d : D) (hne : M.src d ≠ M.tgt d) :
    (M.contractEdge d hne).numEdges + 1 = M.numEdges :=
  M.numEdges_deleteEdge d

private lemma φ_contractEdge_eq (M : CombMap V D) (d : D) (hne : M.src d ≠ M.tgt d) :
    (M.contractEdge d hne).φ = delTwo M.φ (M.α_ne d).symm := by
  let τ := M.σ * Equiv.swap d (M.α d)
  let α₂ := Equiv.swap d (M.α d) * M.α
  have hα₂_d : α₂ d = d := by simp [α₂]
  have hα₂_αd : α₂ (M.α d) = M.α d := by simp [α₂, M.α_invol]
  have hτα₂ : τ * α₂ = M.φ := by simp [τ, α₂, φ, mul_assoc]
  ext x
  change skipTwo τ d (M.α d) (M.α x.val) = skipTwo M.φ d (M.α d) x.val
  have hx : α₂ x.val = M.α x.val := by
    have hm := M.α_mem_del.mpr x.property; exact Equiv.swap_apply_of_ne_of_ne hm.1 hm.2
  rw [← hx, ← Equiv.Perm.mul_apply, skipTwo_mul_of_fixed τ α₂ hα₂_d hα₂_αd, hτα₂]

lemma numFaces_contractEdge (M : CombMap V D) (d : D) (hne : M.src d ≠ M.tgt d) :
    (M.contractEdge d hne).numFaces = M.numFaces := by
  let τ := M.σ * Equiv.swap d (M.α d)
  let α₂ := Equiv.swap d (M.α d) * M.α
  have hα₂_d : α₂ d = d := by simp [α₂]
  have hα₂_αd : α₂ (M.α d) = M.α d := by simp [α₂, M.α_invol]
  have hτα₂ : τ * α₂ = M.φ := by simp [τ, α₂, φ, mul_assoc]
  have hφd_ne : M.φ d ≠ d := fun h ↦ hne (by
    have h' := congrArg M.src h; rw [M.src_φ] at h'; exact h'.symm)
  have hskip_eq : skipPt M.φ d (M.α d) = skipPt τ d (M.α d) := by
    rw [← hτα₂, ← skipPt_mul_of_fixed τ α₂ hα₂_d, Equiv.Perm.mul_apply, hα₂_αd]
  have horb := permOrbitCount_delTwo M.φ (M.α_ne d).symm
  simp only [← M.φ_contractEdge_eq d hne, hφd_ne, ↓reduceIte, add_zero, hskip_eq] at horb
  have hfix_iff : skipPt τ d (M.α d) = M.α d ↔
      ∀ x : {z : D // z ≠ d ∧ z ≠ M.α d}, M.contractVert d hne (M.src x.val) ≠ ⟨M.src d, hne⟩ := by
    refine ⟨fun h x hx ↦ ?_, fun h ↦ by_contra fun hne' ↦ ?_⟩
    · have hsc : τ.SameCycle (M.α d) x.val := (M.sameCycle_contract_τ d hne _ _).mpr
        (by change M.contractVert d hne (M.tgt d) = _; rw [hx]; simp [contractVert])
      have hsc' := (sameCycle_delPt_iff τ d ⟨M.α d, M.α_ne d⟩ ⟨x.val, x.property.1⟩).mpr hsc
      exact x.property.2 (congrArg Subtype.val (hsc'.eq_of_left (Subtype.ext h))).symm
    · have hne_d : skipPt τ d (M.α d) ≠ d := fun h' ↦
        M.α_ne d ((skipPt τ d).injective (h'.trans (skipPt_self τ d).symm))
      have hinv : ∀ z, M.contractVert d hne (M.src (τ z)) =
          M.contractVert d hne (M.src z) := fun z ↦
        ((M.sameCycle_contract_τ d hne z (τ z)).mp Equiv.Perm.SameCycle.rfl.apply_right).symm
      have hsrc := src_skipPt_of_inv (fun z ↦ M.contractVert d hne (M.src z)) τ hinv d (M.α d)
      have hαv : M.contractVert d hne (M.src (M.α d)) = ⟨M.src d, hne⟩ := by
        change M.contractVert d hne (M.tgt d) = _; simp [contractVert]
      exact h ⟨skipPt τ d (M.α d), hne_d, hne'⟩ (hsrc.trans hαv)
  have hiso : (M.contractEdge d hne).numIsolated =
      M.numIsolated + (if skipPt τ d (M.α d) = M.α d then 1 else 0) := by
    let I := Finset.univ.filter fun w : V ↦ ∀ x : D, M.src x ≠ w
    let I' := Finset.univ.filter fun w : {v : V // v ≠ M.tgt d} ↦
      ∀ x : {z : D // z ≠ d ∧ z ≠ M.α d}, M.contractVert d hne (M.src x.val) ≠ w
    let u' : {v : V // v ≠ M.tgt d} := ⟨M.src d, hne⟩
    have hbij : (I'.erase u').card = I.card := by
      refine Finset.card_bij (fun w _ ↦ w.val) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun v hv ↦ ?_)
      · rw [Finset.mem_erase, Finset.mem_filter] at hw; rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun x hx ↦ ?_⟩
        apply hw.2.2 ⟨x, fun h ↦ hw.1 (Subtype.ext (by rw [← hx, h])),
          fun h ↦ w.property (by rw [← hx, h]; rfl)⟩
        simp [contractVert, hx, w.property]
      · rw [Finset.mem_filter] at hv
        have hvv : v ≠ M.tgt d := fun h ↦ hv.2 (M.α d) h.symm
        have hvu : v ≠ M.src d := fun h ↦ hv.2 d h.symm
        refine ⟨⟨v, hvv⟩, Finset.mem_erase.mpr ⟨fun h ↦ hvu (congrArg Subtype.val h),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x hx ↦ ?_⟩⟩, rfl⟩
        by_cases hxt : M.src x.val = M.tgt d
        · have hx' : (⟨M.src d, hne⟩ : {w : V // w ≠ M.tgt d}) = ⟨v, hvv⟩ := by
            simpa [contractVert, hxt] using hx
          exact hvu (congrArg Subtype.val hx').symm
        · have hx' : (⟨M.src x.val, hxt⟩ : {w : V // w ≠ M.tgt d}) = ⟨v, hvv⟩ := by
            simpa [contractVert, hxt] using hx
          exact hv.2 x.val (congrArg Subtype.val hx')
    have hu'_mem : u' ∈ I' ↔ skipPt τ d (M.α d) = M.α d := by rw [hfix_iff]; simp [I', u']
    change I'.card = I.card + _
    by_cases hu' : u' ∈ I'
    · have hcond : skipPt τ d (M.α d) = M.α d := hu'_mem.mp hu'
      simp only [hcond, ↓reduceIte, ← hbij, Finset.card_erase_add_one hu']
    · have hcond : skipPt τ d (M.α d) ≠ M.α d := fun h ↦ hu' (hu'_mem.mpr h)
      simp only [hcond, ↓reduceIte, add_zero, ← hbij, Finset.erase_eq_of_notMem hu']
  unfold numFaces; omega

lemma numComps_contractEdge (M : CombMap V D) (d : D) (hne : M.src d ≠ M.tgt d) :
    (M.contractEdge d hne).numComps = M.numComps := by
  let G := M.toSimpleGraph; let G' := (M.contractEdge d hne).toSimpleGraph
  let π := M.contractVert d hne
  have hduv : G.Adj (M.src d) (M.tgt d) := ⟨hne, d, rfl, rfl⟩
  have hπ_reach : ∀ w : V, G.Reachable (π w).val w := fun w ↦ by
    by_cases h : w = M.tgt d
    · subst h; simp only [π, contractVert, ↓reduceDIte]; exact hduv.reachable
    · simp only [π, contractVert, h, ↓reduceDIte]; exact Reachable.refl _
  have hfwd : ∀ x y : V, G.Reachable x y → G'.Reachable (π x) (π y) := by
    intro x y hxy; rcases hxy with ⟨w⟩
    induction w with
    | nil => exact Reachable.refl _
    | @cons a b c hadj _ ih =>
      refine Reachable.trans ?_ ih
      rcases hadj with ⟨_, e, rfl, rfl⟩
      by_cases h1 : e = d
      · subst h1; have : π (M.src e) = π (M.tgt e) := by simp [π, contractVert, hne]
        rw [this]
      · by_cases h2 : e = M.α d
        · subst h2
          have : π (M.src (M.α d)) = π (M.tgt (M.α d)) := by
            change π (M.tgt d) = π (M.tgt (M.α d)); rw [M.tgt_α]; simp [π, contractVert, hne]
          rw [this]
        · by_cases heq : π (M.src e) = π (M.tgt e)
          · rw [heq]
          · exact (show G'.Adj (π (M.src e)) (π (M.tgt e)) from
              ⟨heq, ⟨e, h1, h2⟩, rfl, rfl⟩).reachable
  have hbwd : ∀ x' y' : {v : V // v ≠ M.tgt d}, G'.Reachable x' y' → G.Reachable x'.val y'.val := by
    intro x' y' hxy; rcases hxy with ⟨w⟩
    induction w with
    | nil => exact Reachable.refl _
    | @cons a b c hadj _ ih =>
      refine Reachable.trans ?_ ih
      rcases hadj with ⟨_, e, ha, hb⟩
      have h1 : G.Reachable a.val (M.src e.val) := by
        have : a = π (M.src e.val) := ha.symm; rw [this]; exact hπ_reach (M.src e.val)
      have h2 : G.Reachable (M.src e.val) (M.tgt e.val) := by
        by_cases he : M.src e.val = M.tgt e.val
        · rw [he]
        · exact (show G.Adj (M.src e.val) (M.tgt e.val) from ⟨he, e.val, rfl, rfl⟩).reachable
      have h3 : G.Reachable (M.tgt e.val) b.val := by
        have : b = π (M.tgt e.val) := hb.symm; rw [this]; exact (hπ_reach (M.tgt e.val)).symm
      exact (h1.trans h2).trans h3
  unfold numComps
  refine (Nat.card_congr
    { toFun := fun c ↦ Quot.liftOn c (fun x ↦ G'.connectedComponentMk (π x)) fun _ _ h ↦
        ConnectedComponent.eq.mpr (hfwd _ _ h)
      invFun := fun c ↦ Quot.liftOn c (fun x' ↦ G.connectedComponentMk x'.val) fun _ _ h ↦
        ConnectedComponent.eq.mpr (hbwd _ _ h)
      left_inv := fun c ↦ ConnectedComponent.ind (fun x ↦ ConnectedComponent.eq.mpr (hπ_reach x)) c
      right_inv := fun c ↦ ConnectedComponent.ind (fun x' ↦
        congrArg G'.connectedComponentMk (by simp [π, contractVert, x'.property])) c }).symm

lemma eulerChar_contractEdge (M : CombMap V D) (d : D) (hne : M.src d ≠ M.tgt d) :
    (M.contractEdge d hne).eulerChar = M.eulerChar := by
  have hV := card_subtype_ne (M.tgt d)
  have hE := M.numEdges_contractEdge d hne
  have hF := M.numFaces_contractEdge d hne
  unfold eulerChar; omega

/-- Planarity is preserved under non-loop edge contraction. -/
theorem isPlanar_contractEdge (M : CombMap V D) (hM : M.IsPlanar) (d : D)
    (hne : M.src d ≠ M.tgt d) : (M.contractEdge d hne).IsPlanar := by
  rw [isPlanar_iff, M.eulerChar_contractEdge d hne, M.numComps_contractEdge d hne]; exact hM

/-- Delete an isolated vertex `v` (`∀ d, M.src d ≠ v`) from `M`. -/
def deleteIsoVertex (M : CombMap V D) (v : V) (hv : ∀ d, M.src d ≠ v) :
    CombMap {w : V // w ≠ v} D where
  α := M.α
  α_invol := M.α_invol
  α_ne := M.α_ne
  σ := M.σ
  src := fun d ↦ ⟨M.src d, hv d⟩
  src_σ := fun d ↦ Subtype.ext (M.src_σ d)
  σ_trans := fun d₁ d₂ h ↦ M.σ_trans d₁ d₂ (congrArg Subtype.val h)

/-- Planarity is preserved under deleting an isolated vertex. -/
theorem isPlanar_deleteIsoVertex (M : CombMap V D) (hM : M.IsPlanar) (v : V)
    (hv : ∀ d, M.src d ≠ v) : (M.deleteIsoVertex v hv).IsPlanar := by
  classical
  have hV := card_subtype_ne v
  have hIso : (M.deleteIsoVertex v hv).numIsolated + 1 = M.numIsolated := by
    let I := Finset.univ.filter fun w : V ↦ ∀ d : D, M.src d ≠ w
    let I' := Finset.univ.filter fun w : {w : V // w ≠ v} ↦ ∀ d : D, M.src d ≠ w.val
    have hvI : v ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
    have hbij : I'.card = (I.erase v).card := Finset.card_bij (fun w _ ↦ w.val)
      (fun w hw ↦ Finset.mem_erase.mpr ⟨w.property, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp hw).2⟩⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ by
        rw [Finset.mem_erase, Finset.mem_filter] at hw
        exact ⟨⟨w, hw.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2.2⟩, rfl⟩)
    have hI' : (M.deleteIsoVertex v hv).numIsolated = I'.card := by
      unfold numIsolated deleteIsoVertex; congr 1; ext w
      simp [I', Subtype.ext_iff]
    rw [hI', hbij]; exact Finset.card_erase_add_one hvI
  have hF : (M.deleteIsoVertex v hv).numFaces + 1 = M.numFaces := by
    unfold numFaces
    change cmPermOrb M.φ + (M.deleteIsoVertex v hv).numIsolated + 1 = _; omega
  have hC : (M.deleteIsoVertex v hv).numComps + 1 = M.numComps := by
    let G := M.toSimpleGraph; let G' := (M.deleteIsoVertex v hv).toSimpleGraph
    have hnv : ∀ u, ¬ G.Adj u v := fun u ⟨_, d, _, htgt⟩ ↦ hv (M.α d) htgt
    have hreach_v : ∀ u, G.Reachable u v → u = v := fun u ⟨w⟩ ↦ by
      have hlast : ∀ {a b : V} (p : G.Walk a b), b = v → a = v := fun p ↦ by
        induction p with
        | nil => intro h; exact h
        | @cons a b c hab q ih =>
          intro hcv; exact absurd (ih hcv ▸ hab) (hnv a)
      exact hlast w rfl
    have hr_iff : ∀ x y : {w : V // w ≠ v}, G'.Reachable x y ↔ G.Reachable x.val y.val := by
      intro x y
      constructor
      · rintro ⟨w⟩
        induction w with
        | nil => exact Reachable.refl _
        | @cons a b c hadj _ ih =>
          rcases hadj with ⟨hne, d, ha, hb⟩
          exact (show G.Adj a.val b.val from ⟨fun h ↦ hne (Subtype.ext h), d,
            congrArg Subtype.val ha, congrArg Subtype.val hb⟩).reachable.trans ih
      · rintro ⟨w⟩
        have hwalk : ∀ {a b : V} (p : G.Walk a b) (ha : a ≠ v) (hb : b ≠ v),
            G'.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := fun p ↦ by
          induction p with
          | nil => intro ha hb; exact Reachable.refl _
          | @cons a b c hadj q ih =>
            intro ha hc
            have hb : b ≠ v := fun h ↦ hnv a (h ▸ hadj)
            rcases hadj with ⟨hne, d, h1, h2⟩
            exact (show G'.Adj ⟨a, ha⟩ ⟨b, hb⟩ from ⟨fun h ↦ hne (congrArg Subtype.val h), d,
              Subtype.ext h1, Subtype.ext h2⟩).reachable.trans (ih hb hc)
        exact hwalk w x.property y.property
    let f : Option G'.ConnectedComponent → G.ConnectedComponent := fun o ↦
      match o with
      | none => G.connectedComponentMk v
      | some c => Quot.liftOn c (fun x ↦ G.connectedComponentMk x.val) fun _ _ h ↦
          ConnectedComponent.eq.mpr ((hr_iff _ _).mp h)
    have hf_bij : Function.Bijective f := by
      constructor
      · rintro (rfl | c₁) (rfl | c₂) hEq
        · rfl
        · refine ConnectedComponent.ind (fun x hEq ↦
            absurd (hreach_v x.val (ConnectedComponent.eq.mp hEq.symm)) x.property) c₂ hEq
        · refine ConnectedComponent.ind (fun x hEq ↦
            absurd (hreach_v x.val (ConnectedComponent.eq.mp hEq)) x.property) c₁ hEq
        · congr 1
          refine ConnectedComponent.ind₂ (fun x y hEq ↦
            ConnectedComponent.eq.mpr ((hr_iff x y).mpr (ConnectedComponent.eq.mp hEq))) c₁ c₂ hEq
      · intro c; refine ConnectedComponent.ind (fun w ↦ ?_) c
        by_cases hw : w = v
        · subst hw; exact ⟨none, rfl⟩
        · exact ⟨some (G'.connectedComponentMk ⟨w, hw⟩), rfl⟩
    unfold numComps
    have _ : Finite G'.ConnectedComponent := Finite.of_surjective _ Quot.mk_surjective
    rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), natCard_option_eq]
  rw [isPlanar_iff] at hM ⊢; unfold eulerChar at hM ⊢
  change (Fintype.card {w : V // w ≠ v} : ℤ) - (M.numEdges : ℤ) + _ = _; omega

end CombMap

end SimpleGraph
