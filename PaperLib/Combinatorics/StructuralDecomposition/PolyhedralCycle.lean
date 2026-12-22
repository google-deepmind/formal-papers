module

public import PaperLib.Combinatorics.StructuralDecomposition.PolyhedralJordan

/-!
# Algebraic Jordan Separation and Existence of Medial Lenses

Proves the combinatorial Jordan Curve Theorem on the $4$-regular medial map $\mathrm{Med}(M)$ of
any `PolyhedralMap` $M$ via iterative edge contraction (`TauCeti.contractRot` /
`TauCeti.deleteInvolution`):

- `IsMedialSimpleCycle`: vertex-injective closed cycle of length $L \ge 3$ in $\mathrm{Med}(M)$.
- `simple_cycle_separates_medial`: contracting the $L$ edges of $\gamma$ raises the Euler
  characteristic from $2$ to $4$ and partitions $\mathrm{Med}(M)$ into two connected, pinch-free,
  Euler-characteristic-$1$ face regions `R` and `medCompl M R` with exact turn-to-vertex-type
  correspondence along $\gamma$.
- `exists_lens`: extracting a shortest vertex-repeating segment of a straight `medialStep`-geodesic
  produces a medial lens `R` (`IsLens M R`) in every polyhedral map.
-/

@[expose] public section

namespace SimpleGraph

section PolyhedralCycle

open Equiv Equiv.Perm TauCeti

variable {D : Type} [Fintype D]

/-- Cyclic successor on `Fin L`. -/
def cycleNext {L : ℕ} (i : Fin L) : Fin L :=
  ⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i))⟩

/-- Cyclic predecessor on `Fin L`. -/
def cyclePrev {L : ℕ} (i : Fin L) : Fin L :=
  ⟨(i.val + L - 1) % L, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i))⟩

theorem cycleNext_val {L : ℕ} (i : Fin L) : (cycleNext i).val = (i.val + 1) % L := rfl

theorem cyclePrev_val {L : ℕ} (i : Fin L) : (cyclePrev i).val = (i.val + L - 1) % L := rfl

@[simp]
theorem cycleNext_cyclePrev {L : ℕ} (i : Fin L) : cycleNext (cyclePrev i) = i := by
  apply Fin.ext
  dsimp only [cycleNext, cyclePrev]
  have hi := i.isLt
  by_cases h0 : i.val = 0
  · rw [h0, zero_add]
    have h1 : (L - 1) % L = L - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_self]
  · have h1 : (i.val + L - 1) % L = i.val - 1 := by
      have : i.val + L - 1 = (i.val - 1) + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]

@[simp]
theorem cyclePrev_cycleNext {L : ℕ} (i : Fin L) : cyclePrev (cycleNext i) = i := by
  apply Fin.ext
  dsimp only [cycleNext, cyclePrev]
  have hi := i.isLt
  by_cases hlast : i.val + 1 = L
  · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega
  · have h1 : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : i.val + 1 + L - 1 = i.val + L := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hi]

theorem cycleNext_ne_self {L : ℕ} (hL : 2 ≤ L) (i : Fin L) : cycleNext i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [cycleNext] at hv
  have hi := i.isLt
  by_cases hlast : i.val + 1 = L
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

theorem cycleNext_cycleNext_ne_self {L : ℕ} (hL : 3 ≤ L) (i : Fin L) :
    cycleNext (cycleNext i) ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [cycleNext] at hv
  have hi := i.isLt
  by_cases h1 : i.val + 1 = L
  · rw [h1, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
  · have hm1 : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    rw [hm1] at hv
    by_cases h2 : i.val + 1 + 1 = L
    · rw [h2, Nat.mod_self] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

/-- A simple closed cycle of length `L ≥ 3` in the medial map `Med(M)`: vertex-injective sequence
of darts `γ : Fin L → D × Bool` whose heads match consecutive tails. -/
def IsMedialSimpleCycle (M : PolyhedralMap D) {L : ℕ} (γ : Fin L → D × Bool) : Prop :=
  3 ≤ L ∧
  Function.Injective (fun i : Fin L ↦ dartVertMk (medialRot M) (γ i)) ∧
  ∀ i : Fin L,
    dartVertMk (medialRot M) (medialInv M (γ i)) =
      dartVertMk (medialRot M) (γ (cycleNext i))

theorem IsMedialSimpleCycle.ne_inv {M : PolyhedralMap D} {L : ℕ} {γ : Fin L → D × Bool}
    (hγ : IsMedialSimpleCycle M γ) (i j : Fin L) : γ i ≠ medialInv M (γ j) := by
  rcases hγ with ⟨hL, hinj, hstep⟩
  intro hEq
  have h1 : dartVertMk (medialRot M) (γ i) = dartVertMk (medialRot M) (γ (cycleNext j)) := by
    rw [hEq, hstep j]
  have hij : i = cycleNext j := hinj h1
  have hEq2 : γ j = medialInv M (γ i) := by rw [hEq, medialInv_apply_self]
  have h2 : dartVertMk (medialRot M) (γ j) = dartVertMk (medialRot M) (γ (cycleNext i)) := by
    rw [hEq2, hstep i]
  have hji : j = cycleNext i := hinj h2
  exact cycleNext_cycleNext_ne_self hL j (by rw [← hij, ← hji])

theorem IsMedialSimpleCycle.injective {M : PolyhedralMap D} {L : ℕ} {γ : Fin L → D × Bool}
    (hγ : IsMedialSimpleCycle M γ) : Function.Injective γ := fun _ _ h ↦
  hγ.2.1 (congrArg (dartVertMk (medialRot M)) h)

/-- Prefix edge-deletion involution after deleting the first `k` edges of `γ`. -/
def cycleDeleteInv [DecidableEq D] (M : PolyhedralMap D) {L : ℕ} (γ : Fin L → D × Bool) :
    ℕ → Perm (D × Bool)
  | 0 => medialInv M
  | k + 1 =>
    if h : k < L then
      deleteInvolution (cycleDeleteInv M γ k) (γ ⟨k, h⟩)
    else cycleDeleteInv M γ k

/-- Prefix edge-contraction rotation after contracting the first `k` edges of `γ`. -/
def cycleContractRot [DecidableEq D] (M : PolyhedralMap D) {L : ℕ} (γ : Fin L → D × Bool) :
    ℕ → Perm (D × Bool)
  | 0 => medialRot M
  | k + 1 =>
    if h : k < L then
      contractRot (cycleContractRot M γ k) (cycleDeleteInv M γ k) (γ ⟨k, h⟩)
    else cycleContractRot M γ k

private theorem cycleDeleteInv_involutive [DecidableEq D] (M : PolyhedralMap D) {L : ℕ}
    (γ : Fin L → D × Bool) (k : ℕ) : Function.Involutive (cycleDeleteInv M γ k) := by
  induction k with
  | zero => exact medialInv_apply_self M
  | succ k ih =>
    simp only [cycleDeleteInv]
    split_ifs
    · exact involutive_deleteInvolution ih _
    · exact ih

private theorem cycleDeleteInv_mul_contractRot [DecidableEq D] (M : PolyhedralMap D) {L : ℕ}
    (γ : Fin L → D × Bool) (k : ℕ) :
    cycleDeleteInv M γ k * cycleContractRot M γ k = medialFaceRot M := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [cycleDeleteInv, cycleContractRot]
    split_ifs
    · rw [deleteInvolution_mul_contractRot (cycleDeleteInv_involutive M γ k), ih]
    · exact ih

private theorem cycleDeleteInv_apply [DecidableEq D] {M : PolyhedralMap D} {L : ℕ}
    {γ : Fin L → D × Bool} (hγ : IsMedialSimpleCycle M γ)
    (k : ℕ) (hk : k ≤ L) (p : D × Bool) :
    ((∃ i : Fin L, i.val < k ∧ (p = γ i ∨ p = medialInv M (γ i))) →
      cycleDeleteInv M γ k p = p) ∧
    ((∀ i : Fin L, i.val < k → p ≠ γ i ∧ p ≠ medialInv M (γ i)) →
      cycleDeleteInv M γ k p = medialInv M p) := by
  induction k generalizing p with
  | zero =>
    refine ⟨fun ⟨i, hi, _⟩ ↦ by omega, fun _ ↦ rfl⟩
  | succ k ih =>
    have hk' : k < L := by omega
    have hstep_del : cycleDeleteInv M γ (k + 1) =
        deleteInvolution (cycleDeleteInv M γ k) (γ ⟨k, hk'⟩) := by
      simp only [cycleDeleteInv, hk', ↓reduceDIte]
    have hγk_not : ∀ i : Fin L, i.val < k →
        γ ⟨k, hk'⟩ ≠ γ i ∧ γ ⟨k, hk'⟩ ≠ medialInv M (γ i) := fun i hi ↦
      ⟨fun h ↦ by
        have := congrArg Fin.val (hγ.injective h); dsimp only at this; omega,
       hγ.ne_inv ⟨k, hk'⟩ i⟩
    have hαk : cycleDeleteInv M γ k (γ ⟨k, hk'⟩) = medialInv M (γ ⟨k, hk'⟩) :=
      (ih (by omega) (γ ⟨k, hk'⟩)).2 hγk_not
    rw [hstep_del]
    constructor
    · rintro ⟨i, hi, hp⟩
      by_cases hik : i.val = k
      · have hiEq : i = ⟨k, hk'⟩ := Fin.ext hik
        rw [hiEq] at hp
        rcases hp with rfl | rfl
        · exact deleteInvolution_apply_self _ _
        · rw [← hαk]
          exact deleteInvolution_apply_partner (cycleDeleteInv_involutive M γ k) _
      · have hlt : i.val < k := by omega
        have hpne1 : p ≠ γ ⟨k, hk'⟩ := by
          rcases hp with rfl | rfl
          · intro h
            have := congrArg Fin.val (hγ.injective h); dsimp only at this; omega
          · exact (hγ.ne_inv ⟨k, hk'⟩ i).symm
        have hpne2 : p ≠ cycleDeleteInv M γ k (γ ⟨k, hk'⟩) := by
          rw [hαk]
          rcases hp with rfl | rfl
          · exact hγ.ne_inv i ⟨k, hk'⟩
          · intro h
            have := congrArg Fin.val (hγ.injective ((medialInv M).injective h))
            dsimp only at this; omega
        rw [deleteInvolution_apply_of_ne (cycleDeleteInv_involutive M γ k) hpne1 hpne2]
        exact (ih (by omega) p).1 ⟨i, hlt, hp⟩
    · intro hnot
      have hpne1 : p ≠ γ ⟨k, hk'⟩ := (hnot ⟨k, hk'⟩ (by simp)).1
      have hpne2 : p ≠ cycleDeleteInv M γ k (γ ⟨k, hk'⟩) := by
        rw [hαk]; exact (hnot ⟨k, hk'⟩ (by simp)).2
      rw [deleteInvolution_apply_of_ne (cycleDeleteInv_involutive M γ k) hpne1 hpne2]
      exact (ih (by omega) p).2 fun i hi ↦ hnot i (by omega)

private theorem cycleContractRot_apply [DecidableEq D] {M : PolyhedralMap D} {L : ℕ}
    {γ : Fin L → D × Bool} (hγ : IsMedialSimpleCycle M γ)
    (k : ℕ) (hk : k ≤ L) (p : D × Bool) :
    ((∃ i : Fin L, i.val < k ∧ (medialRot M p = γ i ∨ medialRot M p = medialInv M (γ i))) →
      cycleContractRot M γ k p = medialInv M (medialRot M p)) ∧
    ((∀ i : Fin L, i.val < k →
        medialRot M p ≠ γ i ∧ medialRot M p ≠ medialInv M (γ i)) →
      cycleContractRot M γ k p = medialRot M p) := by
  induction k with
  | zero =>
    refine ⟨fun ⟨i, hi, _⟩ ↦ by omega, fun _ ↦ rfl⟩
  | succ k ih =>
    have hk' : k < L := by omega
    have hstep_rot : cycleContractRot M γ (k + 1) =
        Equiv.swap (γ ⟨k, hk'⟩) (medialInv M (γ ⟨k, hk'⟩)) * cycleContractRot M γ k := by
      simp only [cycleContractRot, hk', ↓reduceDIte, contractRot_def]
      have hαk : cycleDeleteInv M γ k (γ ⟨k, hk'⟩) = medialInv M (γ ⟨k, hk'⟩) :=
        (cycleDeleteInv_apply hγ k (by omega) (γ ⟨k, hk'⟩)).2 fun i hi ↦
          ⟨fun h ↦ by
            have := congrArg Fin.val (hγ.injective h); dsimp only at this; omega,
           hγ.ne_inv ⟨k, hk'⟩ i⟩
      rw [hαk]
    rw [hstep_rot, Perm.mul_apply]
    constructor
    · rintro ⟨i, hi, hp⟩
      by_cases hik : i.val = k
      · have hiEq : i = ⟨k, hk'⟩ := Fin.ext hik
        rw [hiEq] at hp
        have hnot_prev : ∀ j : Fin L, j.val < k →
            medialRot M p ≠ γ j ∧ medialRot M p ≠ medialInv M (γ j) := fun j hj ↦ by
          rcases hp with h | h <;> rw [h]
          · exact ⟨fun h' ↦ by
              have := congrArg Fin.val (hγ.injective h'); dsimp only at this; omega,
             hγ.ne_inv ⟨k, hk'⟩ j⟩
          · exact ⟨(hγ.ne_inv j ⟨k, hk'⟩).symm, fun h' ↦ by
              have := congrArg Fin.val (hγ.injective ((medialInv M).injective h'))
              dsimp only at this; omega⟩
        rw [(ih (by omega)).2 hnot_prev]
        rcases hp with h | h
        · rw [h, Equiv.swap_apply_left]
        · rw [h, Equiv.swap_apply_right, medialInv_apply_self]
      · have hlt : i.val < k := by omega
        rw [(ih (by omega)).1 ⟨i, hlt, hp⟩]
        have hne1 : medialInv M (medialRot M p) ≠ γ ⟨k, hk'⟩ := by
          rcases hp with h | h <;> rw [h]
          · exact (hγ.ne_inv ⟨k, hk'⟩ i).symm
          · rw [medialInv_apply_self]
            intro h'
            have := congrArg Fin.val (hγ.injective h'); dsimp only at this; omega
        have hne2 : medialInv M (medialRot M p) ≠ medialInv M (γ ⟨k, hk'⟩) := by
          rcases hp with h | h <;> rw [h]
          · intro h'
            have := congrArg Fin.val (hγ.injective ((medialInv M).injective h'))
            dsimp only at this; omega
          · rw [medialInv_apply_self]
            exact hγ.ne_inv i ⟨k, hk'⟩
        exact Equiv.swap_apply_of_ne_of_ne hne1 hne2
    · intro hnot
      rw [(ih (by omega)).2 fun i hi ↦ hnot i (by omega)]
      exact Equiv.swap_apply_of_ne_of_ne (hnot ⟨k, hk'⟩ (by simp)).1
        (hnot ⟨k, hk'⟩ (by simp)).2

private theorem componentCount_eq_one_of_orbit (M : PolyhedralMap D)
    {ρ' α' : Perm (D × Bool)} (hα' : Function.Involutive α')
    (hface : α' * ρ' = medialFaceRot M) (x₀ : D × Bool)
    (S : Finset (M.Vert ⊕ M.Face))
    (hmem : ∀ p : D × Bool,
      medialFaceOf M p ∈ S ↔
        p ∈ MulAction.orbit (Subgroup.closure ({ρ', α'} : Set (Perm (D × Bool)))) x₀)
    (hα_in : ∀ p : D × Bool, medialFaceOf M p ∈ S →
      medialFaceOf M (medialInv M p) ∈ S → α' p = medialInv M p)
    (hα_out : ∀ p : D × Bool, medialFaceOf M p ∈ S →
      medialFaceOf M (medialInv M p) ∉ S → α' p = p) :
    componentCount M S = 1 := by
  classical
  let H : Subgroup (Perm (D × Bool)) := Subgroup.closure ({ρ', α'} : Set (Perm (D × Bool)))
  have hneS : Nonempty (MedDartSub M S) :=
    ⟨⟨x₀, (hmem x₀).mpr (MulAction.mem_orbit_self x₀)⟩⟩
  let GS : Subgroup (Perm (MedDartSub M S)) :=
    Subgroup.closure ({cappedRot M S, cappedInv M S} : Set (Perm (MedDartSub M S)))
  have hρS : cappedRot M S ∈ GS := Subgroup.subset_closure (by simp)
  have hαS : cappedInv M S ∈ GS := Subgroup.subset_closure (by simp)
  have hα_restr : ∀ p : MedDartSub M S, (cappedInv M S p).val = α' p.val := fun p ↦ by
    by_cases hm : medialFaceOf M (medialInv M p.val) ∈ S
    · rw [cappedInv_apply_of_mem M S p hm, hα_in p.val p.mem hm]
    · rw [cappedInv_apply_of_notMem M S p hm, hα_out p.val p.mem hm]
  have hρ_restr : ∀ p : MedDartSub M S, (cappedRot M S p).val = ρ' p.val := fun p ↦ by
    have h1 : cappedRot M S p = cappedInv M S (cappedFaceRot M S p) := by
      have h2 : cappedInv M S (cappedInv M S (cappedRot M S p)) =
          cappedInv M S (cappedFaceRot M S p) := by
        rw [← cappedInv_mul_cappedRot M S, Perm.mul_apply]
      rwa [cappedInv_involutive M S] at h2
    rw [h1, hα_restr, cappedFaceRot_val, ← hface, Perm.mul_apply, hα']
  have hlift : ∀ g ∈ H, ∃ g' ∈ GS, ∀ p : MedDartSub M S, (g' p).val = g p.val := by
    intro g hg
    refine Subgroup.closure_induction
      (fun a ha ↦ by
        rcases ha with rfl | rfl
        · exact ⟨cappedRot M S, hρS, hρ_restr⟩
        · exact ⟨cappedInv M S, hαS, hα_restr⟩)
      ⟨1, GS.one_mem, fun _ ↦ rfl⟩
      (fun a b _ _ ⟨a', ha', hae⟩ ⟨b', hb', hbe⟩ ↦
        ⟨a' * b', GS.mul_mem ha' hb', fun p ↦ by
          rw [Perm.mul_apply, Perm.mul_apply, hae, hbe]⟩)
      (fun a _ ⟨a', ha', hae⟩ ↦ ⟨a'⁻¹, GS.inv_mem ha', fun p ↦ by
        apply a.injective
        rw [← hae (a'⁻¹ p)]
        have h1 : a' (a'⁻¹ p) = p := by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
        have h2 : a (a⁻¹ p.val) = p.val := by rw [← Perm.mul_apply, mul_inv_cancel, Perm.one_apply]
        rw [h1, h2]⟩) hg
  have hpre : MulAction.IsPretransitive GS (MedDartSub M S) := by
    refine ⟨fun x y ↦ ?_⟩
    obtain ⟨⟨g₁, hg₁⟩, hx⟩ := (hmem x.val).mp x.mem
    obtain ⟨⟨g₂, hg₂⟩, hy⟩ := (hmem y.val).mp y.mem
    dsimp only at hx hy
    have hgh : g₂ * g₁⁻¹ ∈ H := H.mul_mem hg₂ (H.inv_mem hg₁)
    obtain ⟨g', hg', hge⟩ := hlift (g₂ * g₁⁻¹) hgh
    refine ⟨⟨g', hg'⟩, MedDartSub.ext ?_⟩
    change (g' x).val = y.val
    rw [hge x, Perm.mul_apply]
    have hx' : g₁ x₀ = x.val := hx
    have hy' : g₂ x₀ = y.val := hy
    have hinv : g₁⁻¹ x.val = x₀ := by
      rw [← hx', ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]
    rw [hinv, hy']
  rw [componentCount_def]
  obtain ⟨p₀⟩ := hneS
  refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b ↦ ?_⟩, ⟨Quotient.mk _ p₀⟩⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep a
  obtain ⟨y, rfl⟩ := Quotient.exists_rep b
  obtain ⟨g, hg⟩ := hpre.exists_smul_eq y x
  exact Quotient.sound ⟨g, hg⟩

/-- **Algebraic Jordan Separation Theorem on `Med(M)`**: every simple closed medial cycle `γ`
separates `Med(M)` into two connected, pinch-free, Euler-characteristic-`1` face regions `R` and
`medCompl M R` to the left and right of `γ`, with exact turn-to-vertex-type correspondence. -/
theorem simple_cycle_separates_medial (M : PolyhedralMap D) {L : ℕ} {γ : Fin L → D × Bool}
    (hγ : IsMedialSimpleCycle M γ) :
    ∃ R : Finset (M.Vert ⊕ M.Face),
      R.Nonempty ∧ R ≠ medAllFaces M ∧
      (∀ i : Fin L, medialFaceOf M (γ i) ∈ R ∧ medialFaceOf M (medialInv M (γ i)) ∉ R) ∧
      (∀ p : D × Bool, (∀ i : Fin L, p ≠ γ i ∧ p ≠ medialInv M (γ i)) →
        (medialFaceOf M p ∈ R ↔ medialFaceOf M (medialInv M p) ∈ R)) ∧
      (∀ v : dartVert (medialRot M),
        (∀ i : Fin L, dartVertMk (medialRot M) (γ i) ≠ v) →
          IsMedInterior M R v ∨ IsMedExterior M R v) ∧
      (∀ i : Fin L,
        let q := medialInv M (γ (cyclePrev i))
        (γ i = (medialRot M ^ 3) q → IsMedCorner M R (dartVertMk (medialRot M) (γ i))) ∧
        (γ i = (medialRot M ^ 2) q → IsMedStraight M R (dartVertMk (medialRot M) (γ i))) ∧
        (γ i = medialRot M q → IsMedReflex M R (dartVertMk (medialRot M) (γ i)))) ∧
      pinchCount M R = 0 ∧
      componentCount M R = 1 ∧ boundaryCycleCount M R = 1 ∧ regionEulerCap M R = 1 ∧
      componentCount M (medCompl M R) = 1 ∧ boundaryCycleCount M (medCompl M R) = 1 ∧
      regionEulerCap M (medCompl M R) = 1 := by
  classical
  rcases hγ with ⟨hL, hinj, hstep⟩
  have hγ_full : IsMedialSimpleCycle M γ := ⟨hL, hinj, hstep⟩
  have houtside_rot : ∀ (k : ℕ) (hk : k ≤ L - 1) (p : D × Bool),
      (∀ i : Fin L, i.val ≤ k →
        dartVertMk (medialRot M) (γ i) ≠ dartVertMk (medialRot M) p) →
      cycleContractRot M γ k p = medialRot M p := fun k hk p hp ↦
    (cycleContractRot_apply hγ_full k (by omega) p).2 fun i hi ↦ by
      constructor
      · intro hEq
        apply hp i (by omega)
        rw [← hEq, dartVertMk_apply]
      · intro hEq
        have hi1 : i.val + 1 ≤ k := by omega
        have hltL : i.val + 1 < L := by omega
        apply hp ⟨i.val + 1, hltL⟩ hi1
        have hnext : cycleNext i = ⟨i.val + 1, hltL⟩ :=
          Fin.ext (by dsimp only [cycleNext]; exact Nat.mod_eq_of_lt hltL)
        rw [← hnext, ← hstep i, ← hEq, dartVertMk_apply]
  have houtside_sc : ∀ (k : ℕ) (hk : k ≤ L - 1) (p q : D × Bool),
      (∀ i : Fin L, i.val ≤ k →
        dartVertMk (medialRot M) (γ i) ≠ dartVertMk (medialRot M) p) →
      ((cycleContractRot M γ k).SameCycle p q ↔ (medialRot M).SameCycle p q) := by
    intro k hk p q hp
    have hpow : ∀ n : ℕ, (cycleContractRot M γ k ^ n) p = (medialRot M ^ n) p := by
      intro n; induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
        refine houtside_rot k hk _ fun i hi hEq ↦ hp i hi ?_
        rwa [dartVertMk_pow] at hEq
    constructor
    · intro hsc
      obtain ⟨n, hn⟩ := sameCycle_iff_exists_nat_pow.mp hsc
      exact sameCycle_iff_exists_nat_pow.mpr ⟨n, by rwa [← hpow n]⟩
    · intro hsc
      obtain ⟨n, hn⟩ := sameCycle_iff_exists_nat_pow.mp hsc
      exact sameCycle_iff_exists_nat_pow.mpr ⟨n, by rwa [hpow n]⟩
  have hpref : ∀ (k : ℕ), k ≤ L - 1 →
      dartEulerChar (cycleContractRot M γ k) (cycleDeleteInv M γ k) = 2 ∧
      MulAction.IsPretransitive
        (Subgroup.closure ({cycleContractRot M γ k, cycleDeleteInv M γ k} :
          Set (Perm (D × Bool)))) (D × Bool) ∧
      (∀ (i j : Fin L), i.val ≤ k → j.val ≤ k →
        ∀ p q : D × Bool,
          dartVertMk (medialRot M) p = dartVertMk (medialRot M) (γ i) →
          dartVertMk (medialRot M) q = dartVertMk (medialRot M) (γ j) →
          (cycleContractRot M γ k).SameCycle p q) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨medial_eulerChar_eq_two M, medial_pretransitive M, fun i j hi hj p q hp hq ↦ ?_⟩
      have hij : i = j := Fin.ext (by omega)
      rw [hij] at hp
      exact dartVertMk_eq_iff.mp (hp.trans hq.symm)
    | succ k ih =>
      obtain ⟨hχk, hconnk, hmergek⟩ := ih (by omega)
      have hkL : k < L := by omega
      have hk1L : k + 1 < L := by omega
      have hαk : cycleDeleteInv M γ k (γ ⟨k, hkL⟩) = medialInv M (γ ⟨k, hkL⟩) :=
        (cycleDeleteInv_apply hγ_full k (by omega) _).2 fun i hi ↦
          ⟨fun h ↦ by
            have := congrArg Fin.val (hγ_full.injective h); dsimp only at this; omega,
           hγ_full.ne_inv ⟨k, hkL⟩ i⟩
      have hnext_k : cycleNext ⟨k, hkL⟩ = ⟨k + 1, hk1L⟩ :=
        Fin.ext (by dsimp only [cycleNext]; exact Nat.mod_eq_of_lt hk1L)
      have hnot_in : ∀ i : Fin L, i.val ≤ k →
          dartVertMk (medialRot M) (γ i) ≠
            dartVertMk (medialRot M) (medialInv M (γ ⟨k, hkL⟩)) := by
        intro i hi hEq
        rw [hstep ⟨k, hkL⟩, hnext_k] at hEq
        have := congrArg Fin.val (hinj hEq); dsimp only at this; omega
      have hnot_sc : ¬ (cycleContractRot M γ k).SameCycle (γ ⟨k, hkL⟩)
          (cycleDeleteInv M γ k (γ ⟨k, hkL⟩)) := by
        rw [hαk]
        intro hsc
        have hsc' := (houtside_sc k (by omega) _ _ hnot_in).mp hsc.symm
        exact hnot_in ⟨k, hkL⟩ le_rfl (dartVertMk_eq_iff.mpr hsc'.symm)
      have hstep_rot : cycleContractRot M γ (k + 1) =
          contractRot (cycleContractRot M γ k) (cycleDeleteInv M γ k) (γ ⟨k, hkL⟩) := by
        simp only [cycleContractRot, hkL, ↓reduceDIte]
      have hstep_del : cycleDeleteInv M γ (k + 1) =
          deleteInvolution (cycleDeleteInv M γ k) (γ ⟨k, hkL⟩) := by
        simp only [cycleDeleteInv, hkL, ↓reduceDIte]
      refine ⟨?_, ?_, ?_⟩
      · rw [hstep_rot, hstep_del,
          dartEulerChar_contract_of_not_sameCycle (cycleDeleteInv_involutive M γ k) hnot_sc, hχk]
      · rw [hstep_rot, hstep_del]
        exact isPretransitive_closure_contractRot_deleteInvolution hnot_sc hconnk
      · intro i j hi hj p q hp hq
        rw [hstep_rot, contractRot_def]
        have hcross : ∀ (a b : D × Bool),
            (cycleContractRot M γ k).SameCycle a (γ ⟨k, hkL⟩) →
            (cycleContractRot M γ k).SameCycle b (cycleDeleteInv M γ k (γ ⟨k, hkL⟩)) →
            (Equiv.swap (γ ⟨k, hkL⟩) (cycleDeleteInv M γ k (γ ⟨k, hkL⟩)) *
              cycleContractRot M γ k).SameCycle a b := fun a b ha hb ↦
          sameCycle_swap_mul_of_not_sameCycle hnot_sc ha hb
        have hnext : dartVertMk (medialRot M) (cycleDeleteInv M γ k (γ ⟨k, hkL⟩)) =
            dartVertMk (medialRot M) (γ ⟨k + 1, hk1L⟩) := by
          rw [hαk, hstep ⟨k, hkL⟩, hnext_k]
        have hv_eq : ∀ (m : Fin L) (x : D × Bool),
            m.val = k + 1 → dartVertMk (medialRot M) x = dartVertMk (medialRot M) (γ m) →
            (cycleContractRot M γ k).SameCycle x (cycleDeleteInv M γ k (γ ⟨k, hkL⟩)) := by
          intro m x hm hx
          have hmEq : m = ⟨k + 1, hk1L⟩ := Fin.ext hm
          rw [hmEq, ← hnext, hαk] at hx
          rw [hαk]
          exact ((houtside_sc k (by omega) _ _ hnot_in).mpr
            (dartVertMk_eq_iff.mp hx.symm)).symm
        by_cases hik : i.val ≤ k <;> by_cases hjk : j.val ≤ k
        · have hp' := hmergek i ⟨k, hkL⟩ hik le_rfl p (γ ⟨k, hkL⟩) hp rfl
          have hq' := hmergek j ⟨k, hkL⟩ hjk le_rfl q (γ ⟨k, hkL⟩) hq rfl
          exact (hcross p _ hp' .rfl).trans (hcross q _ hq' .rfl).symm
        · have hp' := hmergek i ⟨k, hkL⟩ hik le_rfl p (γ ⟨k, hkL⟩) hp rfl
          have hq' := hv_eq j q (by omega) hq
          exact hcross p q hp' hq'
        · have hp' := hv_eq i p (by omega) hp
          have hq' := hmergek j ⟨k, hkL⟩ hjk le_rfl q (γ ⟨k, hkL⟩) hq rfl
          exact (hcross q p hq' hp').symm
        · have hp' := hv_eq i p (by omega) hp
          have hq' := hv_eq j q (by omega) hq
          exact (hcross _ p .rfl hp').symm.trans (hcross _ q .rfl hq')
  -- Contract the final edge `e_{L-1}`: loop contraction raises `dartEulerChar` to `4`
  obtain ⟨hχ_prev, hconn_prev, hmerge_prev⟩ := hpref (L - 1) le_rfl
  let xLast : D × Bool := γ ⟨L - 1, by omega⟩
  have hα_prev_last : cycleDeleteInv M γ (L - 1) xLast = medialInv M xLast :=
    (cycleDeleteInv_apply hγ_full (L - 1) (by omega) xLast).2 fun i hi ↦
      ⟨fun h ↦ by
        have := congrArg Fin.val (hγ_full.injective h); dsimp only at this; omega,
       hγ_full.ne_inv ⟨L - 1, by omega⟩ i⟩
  have hnext_last : cycleNext (⟨L - 1, by omega⟩ : Fin L) = ⟨0, by omega⟩ :=
    Fin.ext (by dsimp only [cycleNext]; rw [Nat.sub_add_cancel (by omega), Nat.mod_self])
  have hloop_sc : (cycleContractRot M γ (L - 1)).SameCycle xLast
      (cycleDeleteInv M γ (L - 1) xLast) := by
    rw [hα_prev_last]
    refine hmerge_prev ⟨L - 1, by omega⟩ ⟨0, by omega⟩ le_rfl (by omega) _ _ rfl ?_
    rw [hstep ⟨L - 1, by omega⟩, hnext_last]
  have hstepL_rot : cycleContractRot M γ L =
      contractRot (cycleContractRot M γ (L - 1)) (cycleDeleteInv M γ (L - 1)) xLast := by
    have hLsub : L = (L - 1) + 1 := by omega
    rw [congrArg (cycleContractRot M γ) hLsub]
    have hlt : L - 1 < L := by omega
    simp only [cycleContractRot, hlt, ↓reduceDIte]; rfl
  have hstepL_del : cycleDeleteInv M γ L =
      deleteInvolution (cycleDeleteInv M γ (L - 1)) xLast := by
    have hLsub : L = (L - 1) + 1 := by omega
    rw [congrArg (cycleDeleteInv M γ) hLsub]
    have hlt : L - 1 < L := by omega
    simp only [cycleDeleteInv, hlt, ↓reduceDIte]; rfl
  let ρL : Perm (D × Bool) := cycleContractRot M γ L
  let αL : Perm (D × Bool) := cycleDeleteInv M γ L
  have hχL : dartEulerChar ρL αL = 4 := by
    have hne : cycleDeleteInv M γ (L - 1) xLast ≠ xLast := by
      rw [hα_prev_last]; exact medialInv_ne_self M xLast
    change dartEulerChar (cycleContractRot M γ L) (cycleDeleteInv M γ L) = 4
    rw [hstepL_rot, hstepL_del,
      dartEulerChar_contract_of_sameCycle (cycleDeleteInv_involutive M γ (L - 1)) hne hloop_sc,
      hχ_prev]
    norm_num
  -- Let `H := ⟨ρL, αL⟩`, `O₁ := H • xLast`, `O₂ := H • (α xLast)`
  let H : Subgroup (Perm (D × Bool)) := Subgroup.closure ({ρL, αL} : Set (Perm (D × Bool)))
  have hρL_H : ρL ∈ H := Subgroup.subset_closure (by simp)
  have hαL_H : αL ∈ H := Subgroup.subset_closure (by simp)
  have hφL_H : medialFaceRot M ∈ H := by
    rw [← cycleDeleteInv_mul_contractRot M γ L]; exact H.mul_mem hαL_H hρL_H
  let O₁ : Set (D × Bool) := MulAction.orbit H xLast
  let O₂ : Set (D × Bool) := MulAction.orbit H (medialInv M xLast)
  have hunion : O₁ ∪ O₂ = Set.univ := by
    let s : Perm (D × Bool) := Equiv.swap xLast (medialInv M xLast)
    have hs_inv : ∀ p ∈ O₁ ∪ O₂, s p ∈ O₁ ∪ O₂ := by
      intro p hp
      by_cases h1 : p = xLast
      · rw [h1, Equiv.swap_apply_left]; exact Or.inr (MulAction.mem_orbit_self _)
      · by_cases h2 : p = medialInv M xLast
        · rw [h2, Equiv.swap_apply_right]; exact Or.inl (MulAction.mem_orbit_self _)
        · rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hH_inv : ∀ g ∈ H, ∀ p ∈ O₁ ∪ O₂, g p ∈ O₁ ∪ O₂ := by
      intro g hg p hp
      rcases hp with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · exact Or.inl ⟨⟨g, hg⟩ * h, rfl⟩
      · exact Or.inr ⟨⟨g, hg⟩ * h, rfl⟩
    have hρ_prev : cycleContractRot M γ (L - 1) = s * ρL := by
      change cycleContractRot M γ (L - 1) = s * cycleContractRot M γ L
      rw [hstepL_rot, contractRot_def, hα_prev_last, ← mul_assoc, Equiv.swap_mul_self, one_mul]
    have hα_prev : cycleDeleteInv M γ (L - 1) = s * αL := by
      change cycleDeleteInv M γ (L - 1) = s * cycleDeleteInv M γ L
      rw [hstepL_del, deleteInvolution_def, hα_prev_last, ← mul_assoc,
        Equiv.swap_mul_self, one_mul]
    have hprev_inv : ∀ g ∈ Subgroup.closure
        ({cycleContractRot M γ (L - 1), cycleDeleteInv M γ (L - 1)} : Set (Perm (D × Bool))),
        ∀ p ∈ O₁ ∪ O₂, g p ∈ O₁ ∪ O₂ := by
      intro g hg
      refine Subgroup.closure_induction
        (fun a ha ↦ by
          rcases ha with rfl | rfl
          · intro p hp; rw [hρ_prev, Perm.mul_apply]; exact hs_inv _ (hH_inv ρL hρL_H p hp)
          · intro p hp; rw [hα_prev, Perm.mul_apply]; exact hs_inv _ (hH_inv αL hαL_H p hp))
        (fun p hp ↦ hp)
        (fun a b _ _ ha hb p hp ↦ ha _ (hb _ hp))
        (fun a _ ha p hp ↦ ?_) hg
      have hpos : 0 < orderOf a := orderOf_pos a
      have hinv : a⁻¹ = a ^ (orderOf a - 1) := by
        apply inv_eq_of_mul_eq_one_right
        rw [← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
      rw [hinv]
      have hpow : ∀ n : ℕ, (a ^ n) p ∈ O₁ ∪ O₂ := by
        intro n; induction n with
        | zero => exact hp
        | succ n ihn => rw [pow_succ', Perm.mul_apply]; exact ha _ ihn
      exact hpow (orderOf a - 1)
    ext p
    simp only [Set.mem_univ, iff_true]
    obtain ⟨⟨g, hg⟩, hgp⟩ := hconn_prev.exists_smul_eq xLast p
    rw [← hgp]
    exact hprev_inv g hg xLast (Or.inl (MulAction.mem_orbit_self _))
  have hdisj : Disjoint O₁ O₂ := by
    by_contra hnot
    rw [Set.not_disjoint_iff] at hnot
    obtain ⟨z, ⟨g₁, hg₁⟩, ⟨g₂, hg₂⟩⟩ := hnot
    dsimp only at hg₁ hg₂
    have hO₂_sub : O₂ ⊆ O₁ := by
      rintro y ⟨h, rfl⟩
      exact ⟨h * g₂⁻¹ * g₁, by
        change (h * g₂⁻¹ * g₁) • xLast = h • medialInv M xLast
        rw [mul_smul, mul_smul, hg₁, ← hg₂, inv_smul_smul]⟩
    have hpre : MulAction.IsPretransitive H (D × Bool) := by
      refine ⟨fun a b ↦ ?_⟩
      have ha : a ∈ O₁ := by
        have := Set.mem_univ a; rw [← hunion] at this
        rcases this with h | h
        · exact h
        · exact hO₂_sub h
      have hb : b ∈ O₁ := by
        have := Set.mem_univ b; rw [← hunion] at this
        rcases this with h | h
        · exact h
        · exact hO₂_sub h
      obtain ⟨gₐ, rfl⟩ := ha
      obtain ⟨g_b, rfl⟩ := hb
      exact ⟨g_b * gₐ⁻¹, by rw [mul_smul, inv_smul_smul]⟩
    have hle2 := @dartEulerChar_le_two_of_isPretransitive _ _ ⟨xLast⟩ ρL αL hpre
    omega
  -- Explicit formulas for `ρL` and `αL`
  have hαL_fix : ∀ i : Fin L,
      αL (γ i) = γ i ∧ αL (medialInv M (γ i)) = medialInv M (γ i) :=
    fun i ↦
      ⟨(cycleDeleteInv_apply hγ_full L le_rfl (γ i)).1 ⟨i, i.isLt, Or.inl rfl⟩,
       (cycleDeleteInv_apply hγ_full L le_rfl (medialInv M (γ i))).1 ⟨i, i.isLt, Or.inr rfl⟩⟩
  have hαL_out : ∀ p : D × Bool, (∀ i : Fin L, p ≠ γ i ∧ p ≠ medialInv M (γ i)) →
      αL p = medialInv M p := fun p hp ↦
    (cycleDeleteInv_apply hγ_full L le_rfl p).2 fun i _ ↦ hp i
  have hρL_hit : ∀ (p : D × Bool) (i : Fin L),
      (medialRot M p = γ i ∨ medialRot M p = medialInv M (γ i)) →
      ρL p = medialInv M (medialRot M p) := fun p i hi ↦
    (cycleContractRot_apply hγ_full L le_rfl p).1 ⟨i, i.isLt, hi⟩
  have hρL_out : ∀ p : D × Bool,
      (∀ i : Fin L, medialRot M p ≠ γ i ∧ medialRot M p ≠ medialInv M (γ i)) →
      ρL p = medialRot M p := fun p hp ↦
    (cycleContractRot_apply hγ_full L le_rfl p).2 fun i _ ↦ hp i
  -- Explicit action of `ρL` on the 4 darts around each cycle vertex `v_j`
  have hstep_arc : ∀ (j : Fin L),
      let q := medialInv M (γ (cyclePrev j))
      (γ j = (medialRot M ^ 3) q →
        ρL ((medialRot M ^ 3) q) = γ (cyclePrev j) ∧
        ρL q = medialRot M q ∧ ρL (medialRot M q) = (medialRot M ^ 2) q ∧
        ρL ((medialRot M ^ 2) q) = medialInv M (γ j)) ∧
      (γ j = (medialRot M ^ 2) q →
        ρL ((medialRot M ^ 2) q) = (medialRot M ^ 3) q ∧
        ρL ((medialRot M ^ 3) q) = γ (cyclePrev j) ∧
        ρL q = medialRot M q ∧ ρL (medialRot M q) = medialInv M (γ j)) ∧
      (γ j = medialRot M q →
        ρL (medialRot M q) = (medialRot M ^ 2) q ∧
        ρL ((medialRot M ^ 2) q) = (medialRot M ^ 3) q ∧
        ρL ((medialRot M ^ 3) q) = γ (cyclePrev j) ∧
        ρL q = medialInv M (γ j)) := by
    intro j
    set q := medialInv M (γ (cyclePrev j))
    have hqv : dartVertMk (medialRot M) q = dartVertMk (medialRot M) (γ j) := by
      rw [hstep (cyclePrev j), cycleNext_cyclePrev]
    have hnot_cy : ∀ p : D × Bool, dartVertMk (medialRot M) p = dartVertMk (medialRot M) q →
        p ≠ q → p ≠ γ j → ∀ i : Fin L, p ≠ γ i ∧ p ≠ medialInv M (γ i) := by
      intro p hp hpq hpj i
      constructor
      · intro hEq
        have hij : i = j := hinj (by dsimp only; rw [← hEq, hp, hqv])
        exact hpj (by rwa [hij] at hEq)
      · intro hEq
        have hij : cycleNext i = j := hinj (by dsimp only; rw [← hstep i, ← hEq, hp, hqv])
        have hi : i = cyclePrev j := by rw [← hij, cyclePrev_cycleNext]
        exact hpq (by rwa [hi] at hEq)
    have h4 := medialRot_four_distinct M q
    obtain ⟨h11, h12, h13, _, _, _, _, _, _⟩ := medialRot_pow_step M q
    have hρ3_end : ρL ((medialRot M ^ 3) q) = γ (cyclePrev j) := by
      have hhit := hρL_hit ((medialRot M ^ 3) q) (cyclePrev j) (Or.inr h13)
      rw [hhit, h13, medialInv_apply_self]
    have hne01 : medialRot M q ≠ q := fun h ↦ by
      have := h4 (a₁ := ⟨1, by omega⟩) (a₂ := ⟨0, by omega⟩) (by simpa using h)
      simp at this
    have hne02 : (medialRot M ^ 2) q ≠ q := fun h ↦ by
      have := h4 (a₁ := ⟨2, by omega⟩) (a₂ := ⟨0, by omega⟩) (by simpa using h)
      simp at this
    have hne03 : (medialRot M ^ 3) q ≠ q := fun h ↦ by
      have := h4 (a₁ := ⟨3, by omega⟩) (a₂ := ⟨0, by omega⟩) (by simpa using h)
      simp at this
    have hne12 : medialRot M q ≠ (medialRot M ^ 2) q := fun h ↦ by
      have := h4 (a₁ := ⟨1, by omega⟩) (a₂ := ⟨2, by omega⟩) (by simpa using h)
      simp at this
    have hne13 : medialRot M q ≠ (medialRot M ^ 3) q := fun h ↦ by
      have := h4 (a₁ := ⟨1, by omega⟩) (a₂ := ⟨3, by omega⟩) (by simpa using h)
      simp at this
    have hne23 : (medialRot M ^ 2) q ≠ (medialRot M ^ 3) q := fun h ↦ by
      have := h4 (a₁ := ⟨2, by omega⟩) (a₂ := ⟨3, by omega⟩) (by simpa using h)
      simp at this
    refine ⟨fun h3 ↦ ?_, fun h2 ↦ ?_, fun h1 ↦ ?_⟩
    · refine ⟨hρ3_end,
        hρL_out q (hnot_cy _ (dartVertMk_apply _ _) hne01 (by rw [h3]; exact hne13)),
        by rw [hρL_out (medialRot M q) (by
            rw [h11]; exact hnot_cy _ (dartVertMk_pow _ 2 _) hne02 (by rw [h3]; exact hne23)),
          h11],
        by rw [hρL_hit ((medialRot M ^ 2) q) j (Or.inl (by rw [h12, h3])), h12, ← h3]⟩
    · refine ⟨by rw [hρL_out ((medialRot M ^ 2) q) (by
            rw [h12]; exact hnot_cy _ (dartVertMk_pow _ 3 _) hne03 (by rw [h2]; exact hne23.symm)),
          h12],
        hρ3_end,
        hρL_out q (hnot_cy _ (dartVertMk_apply _ _) hne01 (by rw [h2]; exact hne12)),
        by rw [hρL_hit (medialRot M q) j (Or.inl (by rw [h11, h2])), h11, ← h2]⟩
    · refine ⟨by rw [hρL_out (medialRot M q) (by
            rw [h11]; exact hnot_cy _ (dartVertMk_pow _ 2 _) hne02 (by rw [h1]; exact hne12.symm)),
          h11],
        by rw [hρL_out ((medialRot M ^ 2) q) (by
            rw [h12]; exact hnot_cy _ (dartVertMk_pow _ 3 _) hne03 (by rw [h1]; exact hne13.symm)),
          h12],
        hρ3_end,
        by rw [hρL_hit q j (Or.inl h1.symm), ← h1]⟩
  have hγ_turn : ∀ j : Fin L,
      let q := medialInv M (γ (cyclePrev j))
      γ j = medialRot M q ∨ γ j = (medialRot M ^ 2) q ∨
        γ j = (medialRot M ^ 3) q := fun j ↦ by
    set q := medialInv M (γ (cyclePrev j))
    have hsc : (medialRot M).SameCycle q (γ j) :=
      dartVertMk_eq_iff.mp (by rw [hstep (cyclePrev j), cycleNext_cyclePrev])
    rcases (medialRot_orbit_eq M q (γ j)).mp hsc with h0 | h1 | h2 | h3
    · exact absurd h0 (hγ_full.ne_inv j (cyclePrev j))
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h3)
  have hρL_O₁ : ∀ a b : D × Bool, ρL a = b → b ∈ O₁ → a ∈ O₁ :=
    fun a b hab ⟨g, hg⟩ ↦ by
      dsimp only at hg
      exact ⟨⟨ρL⁻¹, H.inv_mem hρL_H⟩ * g, by
        change ρL⁻¹ (g • xLast) = a
        rw [hg, ← hab, ← Perm.mul_apply, inv_mul_cancel, Perm.one_apply]⟩
  have hρL_O₂ : ∀ a b : D × Bool, ρL a = b → a ∈ O₂ → b ∈ O₂ :=
    fun a b hab ⟨g, hg⟩ ↦ by
      dsimp only at hg
      exact ⟨⟨ρL, hρL_H⟩ * g, by change ρL (g • medialInv M xLast) = b; rw [hg, hab]⟩
  have hstep_O₁ : ∀ j : Fin L, γ (cyclePrev j) ∈ O₁ → γ j ∈ O₁ := fun j hj ↦ by
    rcases hγ_turn j with h1 | h2 | h3
    · obtain ⟨ha, hb, hc, _⟩ := (hstep_arc j).2.2 h1
      rw [h1]; exact hρL_O₁ _ _ ha (hρL_O₁ _ _ hb (hρL_O₁ _ _ hc hj))
    · obtain ⟨ha, hb, _, _⟩ := (hstep_arc j).2.1 h2
      rw [h2]; exact hρL_O₁ _ _ ha (hρL_O₁ _ _ hb hj)
    · obtain ⟨ha, _, _, _⟩ := (hstep_arc j).1 h3
      rw [h3]; exact hρL_O₁ _ _ ha hj
  have hstep_O₂ : ∀ j : Fin L,
      medialInv M (γ (cyclePrev j)) ∈ O₂ → medialInv M (γ j) ∈ O₂ :=
    fun j hj ↦ by
      rcases hγ_turn j with h1 | h2 | h3
      · obtain ⟨_, _, _, hd⟩ := (hstep_arc j).2.2 h1
        exact hρL_O₂ _ _ hd hj
      · obtain ⟨_, _, hc, hd⟩ := (hstep_arc j).2.1 h2
        exact hρL_O₂ _ _ hd (hρL_O₂ _ _ hc hj)
      · obtain ⟨_, hb, hc, hd⟩ := (hstep_arc j).1 h3
        exact hρL_O₂ _ _ hd (hρL_O₂ _ _ hc (hρL_O₂ _ _ hb hj))
  have hprev_zero : cyclePrev (⟨0, by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ :=
    Fin.ext (by dsimp only [cyclePrev]; rw [zero_add, Nat.mod_eq_of_lt (by omega)])
  have hprev_succ : ∀ (n : ℕ) (hn : n + 1 < L),
      cyclePrev ⟨n + 1, hn⟩ = ⟨n, by omega⟩ := fun n hn ↦
    Fin.ext (by
      dsimp only [cyclePrev]
      have : n + 1 + L - 1 = n + L := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)])
  have hγ_mem_O₁ : ∀ j : Fin L, γ j ∈ O₁ := by
    have hnat : ∀ n : ℕ, (hn : n < L) → γ ⟨n, hn⟩ ∈ O₁ := by
      intro n; induction n with
      | zero =>
        intro h0
        exact hstep_O₁ ⟨0, h0⟩ (by rw [hprev_zero]; exact MulAction.mem_orbit_self _)
      | succ n ih =>
        intro hn
        exact hstep_O₁ ⟨n + 1, hn⟩ (by rw [hprev_succ n hn]; exact ih (by omega))
    intro j; exact hnat j.val j.isLt
  have hαγ_mem_O₂ : ∀ j : Fin L, medialInv M (γ j) ∈ O₂ := by
    have hnat : ∀ n : ℕ, (hn : n < L) → medialInv M (γ ⟨n, hn⟩) ∈ O₂ := by
      intro n; induction n with
      | zero =>
        intro h0
        exact hstep_O₂ ⟨0, h0⟩ (by rw [hprev_zero]; exact MulAction.mem_orbit_self _)
      | succ n ih =>
        intro hn
        exact hstep_O₂ ⟨n + 1, hn⟩ (by rw [hprev_succ n hn]; exact ih (by omega))
    intro j; exact hnat j.val j.isLt
  -- Define `R` as the finset of medial faces whose darts lie in `O₁`
  let R : Finset (M.Vert ⊕ M.Face) :=
    (medAllFaces M).filter fun f ↦ ∃ p : D × Bool, medialFaceOf M p = f ∧ p ∈ O₁
  have hmem_R : ∀ p : D × Bool, medialFaceOf M p ∈ R ↔ p ∈ O₁ := fun p ↦ by
    simp only [R, Finset.mem_filter, mem_medAllFaces, true_and]
    constructor
    · rintro ⟨q, hq, ⟨g, hg⟩⟩
      dsimp only at hg
      obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp ((medialFaceOf_eq_iff M).mp hq)
      exact ⟨⟨medialFaceRot M ^ k, H.pow_mem hφL_H k⟩ * g, by
        change (medialFaceRot M ^ k) (g • xLast) = p; rw [hg, hk]⟩
    · exact fun hp ↦ ⟨p, rfl, hp⟩
  have hmem_compl : ∀ p : D × Bool,
      medialFaceOf M p ∈ medCompl M R ↔ p ∈ O₂ := fun p ↦ by
    rw [mem_medCompl, hmem_R]
    constructor
    · intro hnot
      have h := Set.mem_univ p; rw [← hunion] at h
      exact h.resolve_left hnot
    · exact fun hp2 hp1 ↦ Set.disjoint_left.mp hdisj hp1 hp2
  have hR_ne : R.Nonempty :=
    ⟨medialFaceOf M xLast, (hmem_R xLast).mpr (MulAction.mem_orbit_self _)⟩
  have hR_proper : R ≠ medAllFaces M := fun hEq ↦ by
    have h1 : medialFaceOf M (medialInv M xLast) ∈ R := by rw [hEq]; exact mem_medAllFaces M _
    exact Set.disjoint_left.mp hdisj ((hmem_R _).mp h1) (MulAction.mem_orbit_self _)
  have hγ_sides : ∀ i : Fin L,
      medialFaceOf M (γ i) ∈ R ∧ medialFaceOf M (medialInv M (γ i)) ∉ R :=
    fun i ↦ ⟨(hmem_R _).mpr (hγ_mem_O₁ i),
      fun h ↦ Set.disjoint_left.mp hdisj ((hmem_R _).mp h) (hαγ_mem_O₂ i)⟩
  have hout_inv : ∀ p : D × Bool, (∀ i : Fin L, p ≠ γ i ∧ p ≠ medialInv M (γ i)) →
      (medialFaceOf M p ∈ R ↔ medialFaceOf M (medialInv M p) ∈ R) := fun p hp ↦ by
    rw [hmem_R, hmem_R, ← hαL_out p hp]
    constructor
    · rintro ⟨g, hg⟩
      dsimp only at hg
      exact ⟨⟨αL, hαL_H⟩ * g, by change αL (g • xLast) = αL p; rw [hg]⟩
    · rintro ⟨g, hg⟩
      dsimp only at hg
      exact ⟨⟨αL, hαL_H⟩ * g, by
        change αL (g • xLast) = p; rw [hg]; exact cycleDeleteInv_involutive M γ L p⟩
  have hv_out : ∀ v : dartVert (medialRot M),
      (∀ i : Fin L, dartVertMk (medialRot M) (γ i) ≠ v) →
      IsMedInterior M R v ∨ IsMedExterior M R v := by
    intro v hv
    obtain ⟨p₀, rfl⟩ := dartVert_exists_rep (medialRot M) v
    have hrot_eq : ∀ q : D × Bool, dartVertMk (medialRot M) q = dartVertMk (medialRot M) p₀ →
        ρL q = medialRot M q := fun q hq ↦
      hρL_out q fun i ↦
        ⟨fun hEq ↦ hv i (by rw [← hEq, dartVertMk_apply, hq]),
         fun hEq ↦ hv (cycleNext i) (by rw [← hstep i, ← hEq, dartVertMk_apply, hq])⟩
    have hsame : ∀ q : D × Bool, dartVertMk (medialRot M) q = dartVertMk (medialRot M) p₀ →
        (medialFaceOf M q ∈ R ↔ medialFaceOf M p₀ ∈ R) := by
      intro q hq
      obtain ⟨k, hk⟩ := sameCycle_iff_exists_nat_pow.mp (dartVertMk_eq_iff.mp hq.symm)
      have hpow : ∀ n : ℕ, (ρL ^ n) p₀ = (medialRot M ^ n) p₀ := by
        intro n; induction n with
        | zero => rfl
        | succ n ih =>
          rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]
          exact hrot_eq _ (dartVertMk_pow _ n p₀)
      rw [hmem_R, hmem_R, ← hk, ← hpow k]
      constructor
      · rintro ⟨g, hg⟩
        dsimp only at hg
        exact ⟨⟨ρL ^ (-(k : ℤ)), H.zpow_mem hρL_H _⟩ * g, by
          change (ρL ^ (-(k : ℤ))) (g • xLast) = p₀
          rw [hg, ← zpow_natCast, ← Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero,
            Perm.one_apply]⟩
      · rintro ⟨g, hg⟩
        dsimp only at hg
        exact ⟨⟨ρL ^ k, H.pow_mem hρL_H k⟩ * g, by
          change (ρL ^ k) (g • xLast) = (ρL ^ k) p₀; rw [hg]⟩
    by_cases hp0 : medialFaceOf M p₀ ∈ R
    · exact Or.inl fun q hq ↦ (hsame q hq).mpr hp0
    · exact Or.inr fun q hq ↦ mt (hsame q hq).mp hp0
  -- Exact turn characterization at every cycle vertex `v_i`
  have hturns : ∀ i : Fin L,
      let q := medialInv M (γ (cyclePrev i))
      (γ i = (medialRot M ^ 3) q → IsMedCorner M R (dartVertMk (medialRot M) (γ i))) ∧
      (γ i = (medialRot M ^ 2) q → IsMedStraight M R (dartVertMk (medialRot M) (γ i))) ∧
      (γ i = medialRot M q → IsMedReflex M R (dartVertMk (medialRot M) (γ i))) := by
    intro i
    set q := medialInv M (γ (cyclePrev i))
    have hq_O₂ : q ∈ O₂ := hαγ_mem_O₂ (cyclePrev i)
    have hprev_O₁ : γ (cyclePrev i) ∈ O₁ := hγ_mem_O₁ (cyclePrev i)
    have hnotR : ∀ p : D × Bool, p ∈ O₂ → medialFaceOf M p ∉ R := fun p hp2 hp1 ↦
      Set.disjoint_left.mp hdisj ((hmem_R p).mp hp1) hp2
    obtain ⟨h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ := medialRot_pow_step M q
    refine ⟨fun h3 ↦ ?_, fun h2 ↦ ?_, fun h1 ↦ ?_⟩
    · obtain ⟨ha, hb, hc, _⟩ := (hstep_arc i).1 h3
      have h0 : medialFaceOf M q ∉ R := hnotR q hq_O₂
      have h1' : medialFaceOf M (medialRot M q) ∉ R := hnotR _ (hρL_O₂ _ _ hb hq_O₂)
      have h2' : medialFaceOf M ((medialRot M ^ 2) q) ∉ R :=
        hnotR _ (hρL_O₂ _ _ hc (hρL_O₂ _ _ hb hq_O₂))
      have h3' : medialFaceOf M ((medialRot M ^ 3) q) ∈ R :=
        (hmem_R _).mpr (hρL_O₁ _ _ ha hprev_O₁)
      exact ⟨(medialRot M ^ 3) q, by rw [← h3], h3',
        by rw [h13]; exact h0, by rw [h23]; exact h1', by rw [h33]; exact h2'⟩
    · obtain ⟨ha, hb, hc, _⟩ := (hstep_arc i).2.1 h2
      have h0 : medialFaceOf M q ∉ R := hnotR q hq_O₂
      have h1' : medialFaceOf M (medialRot M q) ∉ R := hnotR _ (hρL_O₂ _ _ hc hq_O₂)
      have h3' : medialFaceOf M ((medialRot M ^ 3) q) ∈ R :=
        (hmem_R _).mpr (hρL_O₁ _ _ hb hprev_O₁)
      have h2' : medialFaceOf M ((medialRot M ^ 2) q) ∈ R :=
        (hmem_R _).mpr (hρL_O₁ _ _ ha (hρL_O₁ _ _ hb hprev_O₁))
      exact ⟨(medialRot M ^ 2) q, by rw [← h2], h2',
        by rw [h12]; exact h3', by rw [h22]; exact h0, by rw [h32]; exact h1'⟩
    · obtain ⟨ha, hb, hc, _⟩ := (hstep_arc i).2.2 h1
      have h0 : medialFaceOf M q ∉ R := hnotR q hq_O₂
      have h3' : medialFaceOf M ((medialRot M ^ 3) q) ∈ R :=
        (hmem_R _).mpr (hρL_O₁ _ _ hc hprev_O₁)
      have h2' : medialFaceOf M ((medialRot M ^ 2) q) ∈ R :=
        (hmem_R _).mpr (hρL_O₁ _ _ hb (hρL_O₁ _ _ hc hprev_O₁))
      have h1' : medialFaceOf M (medialRot M q) ∈ R :=
        (hmem_R _).mpr (hρL_O₁ _ _ ha (hρL_O₁ _ _ hb (hρL_O₁ _ _ hc hprev_O₁)))
      exact ⟨medialRot M q, by rw [← h1], h1',
        by rw [h11]; exact h2', by rw [h21]; exact h3', by rw [h31]; exact h0⟩
  -- Pinch-free: no vertex is a pinch of `R`
  have hpinch : pinchCount M R = 0 := by
    have hempty : ({v : dartVert (medialRot M) | IsMedPinch M R v} : Set _) = ∅ := by
      ext v; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
      intro hp
      by_cases hex : ∃ i : Fin L, dartVertMk (medialRot M) (γ i) = v
      · obtain ⟨i, rfl⟩ := hex
        rcases hp with ⟨p, hvp, hp0, hp1, hp2, hp3⟩
        have hchar := medVert_char_pred M R p
        have hnot_c : ¬ IsMedCorner M R (dartVertMk (medialRot M) (γ i)) := by
          rw [← hvp, hchar.1]; tauto
        have hnot_s : ¬ IsMedStraight M R (dartVertMk (medialRot M) (γ i)) := by
          rw [← hvp, hchar.2.1]; tauto
        have hnot_r : ¬ IsMedReflex M R (dartVertMk (medialRot M) (γ i)) := by
          rw [← hvp, hchar.2.2.2]; tauto
        rcases hγ_turn i with h1 | h2 | h3
        · exact hnot_r ((hturns i).2.2 h1)
        · exact hnot_s ((hturns i).2.1 h2)
        · exact hnot_c ((hturns i).1 h3)
      · push Not at hex
        rcases hp with ⟨p, rfl, hp0, hp1, _, _⟩
        rcases hv_out _ hex with hint | hext
        · exact hp1 (hint _ (dartVertMk_apply _ _))
        · exact hext p rfl hp0
    rw [pinchCount_def, hempty, Set.ncard_empty]
  -- Connectivity of `R` and `medCompl M R`
  have hcomp_R : componentCount M R = 1 :=
    componentCount_eq_one_of_orbit M (cycleDeleteInv_involutive M γ L)
      (cycleDeleteInv_mul_contractRot M γ L) xLast R hmem_R
      (fun p hp hαp ↦ by
        refine hαL_out p fun i ↦ ⟨fun hEq ↦ ?_, fun hEq ↦ ?_⟩
        · rw [hEq] at hαp; exact (hγ_sides i).2 hαp
        · rw [hEq] at hp; exact (hγ_sides i).2 hp)
      (fun p hp hαp ↦ by
        by_contra hne
        have hc : ∃ i : Fin L, p = γ i ∨ p = medialInv M (γ i) := by
          by_contra hnot; push Not at hnot
          exact hαp ((hout_inv p hnot).mp hp)
        rcases hc with ⟨i, rfl | rfl⟩
        · exact hne (hαL_fix i).1
        · exact (hγ_sides i).2 hp)
  have hcomp_C : componentCount M (medCompl M R) = 1 :=
    componentCount_eq_one_of_orbit M (cycleDeleteInv_involutive M γ L)
      (cycleDeleteInv_mul_contractRot M γ L) (medialInv M xLast) (medCompl M R) hmem_compl
      (fun p hp hαp ↦ by
        rw [mem_medCompl] at hp hαp
        refine hαL_out p fun i ↦ ⟨fun hEq ↦ ?_, fun hEq ↦ ?_⟩
        · rw [hEq] at hp; exact hp (hγ_sides i).1
        · rw [hEq, medialInv_apply_self] at hαp; exact hαp (hγ_sides i).1)
      (fun p hp hαp ↦ by
        rw [mem_medCompl] at hp hαp
        by_contra hne
        have hc : ∃ i : Fin L, p = γ i ∨ p = medialInv M (γ i) := by
          by_contra hnot; push Not at hnot
          exact hαp (mt (hout_inv p hnot).mpr hp)
        rcases hc with ⟨i, rfl | rfl⟩
        · exact hp (hγ_sides i).1
        · exact hne (hαL_fix i).2)
  -- Deduce `boundaryCycleCount = 1` and `regionEulerCap = 1` on both sides via Gauss–Bonnet
  have hC_proper : medCompl M R ≠ medAllFaces M := fun hEq ↦ by
    have h1 : medialFaceOf M xLast ∈ medCompl M R := by rw [hEq]; exact mem_medAllFaces M _
    rw [mem_medCompl] at h1
    exact h1 ((hmem_R xLast).mpr (MulAction.mem_orbit_self _))
  have hgb1 := discrete_gauss_bonnet M R
  have hgb2 := discrete_gauss_bonnet M (medCompl M R)
  rw [cornerCount_compl, reflexCount_compl, pinchCount_compl, hpinch] at hgb2
  rw [hpinch] at hgb1
  have hcurv_add := regionCurvature_add_compl M R
  have hχ_sum : regionEulerCap M R + regionEulerCap M (medCompl M R) = 2 := by omega
  have hb1_ge := componentCount_le_boundaryCycleCount M R hR_proper
  have hb2_ge := componentCount_le_boundaryCycleCount M (medCompl M R) hC_proper
  have hle1 := regionEulerCap_add_boundaryCycleCount_le M R
  have hle2 := regionEulerCap_add_boundaryCycleCount_le M (medCompl M R)
  exact ⟨R, hR_ne, hR_proper, hγ_sides, hout_inv, hv_out, hturns, hpinch,
    hcomp_R, by omega, by omega, hcomp_C, by omega, by omega⟩

private theorem nonempty_of_polyhedralMap (M : PolyhedralMap D) : Nonempty D := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h0 := M.eulerChar_eq_two
  rw [dartEulerChar_def] at h0
  let : IsEmpty (dartVert M.rot) :=
    ⟨fun q ↦ Quotient.rec (fun d ↦ IsEmpty.false d) (fun _ _ _ ↦ Subsingleton.elim _ _) q⟩
  let : IsEmpty (dartVert M.faceRot) :=
    ⟨fun q ↦ Quotient.rec (fun d ↦ IsEmpty.false d) (fun _ _ _ ↦ Subsingleton.elim _ _) q⟩
  let : Fintype (dartVert M.rot) := Fintype.ofIsEmpty
  let : Fintype (dartVert M.faceRot) := Fintype.ofIsEmpty
  have hv : orbitCount M.rot = 0 := by
    rw [orbitCount_def]; change Nat.card (dartVert M.rot) = 0
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero
  have hf : orbitCount M.faceRot = 0 := by
    rw [orbitCount_def]; change Nat.card (dartVert M.faceRot) = 0
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_eq_zero
  have he : involutionEdgeCount M.inv = 0 := by
    have h2 := two_mul_involutionEdgeCount M.inv_involutive
    have hcard : Fintype.card {d : D // M.inv d ≠ d} = 0 := Fintype.card_eq_zero
    omega
  change (orbitCount M.rot : ℤ) - involutionEdgeCount M.inv + orbitCount M.faceRot = 2 at h0
  omega

/-- **Existence of a medial lens**: every polyhedral map `M` admits a medial lens `R` (obtained
from a shortest vertex-repeating segment along a straight `medialStep M`-geodesic). -/
theorem exists_lens (M : PolyhedralMap D) : ∃ R : Finset (M.Vert ⊕ M.Face), IsLens M R := by
  classical
  obtain ⟨d₀⟩ := nonempty_of_polyhedralMap M
  let p₀ : D × Bool := (d₀, false)
  let seq (t : ℕ) : D × Bool := (medialStep M ^ t) p₀
  have hex : ∃ L : ℕ, 0 < L ∧ ∃ a : ℕ,
      dartVertMk (medialRot M) (seq a) = dartVertMk (medialRot M) (seq (a + L)) := by
    refine ⟨orderOf (medialStep M), orderOf_pos _, 0, ?_⟩
    simp only [seq, zero_add, pow_zero, pow_orderOf_eq_one, Perm.one_apply]
  obtain ⟨hLpos, a, ha⟩ := Nat.find_spec hex
  set L : ℕ := Nat.find hex
  have hLmin : ∀ L' : ℕ, 0 < L' → L' < L →
      ∀ b : ℕ, dartVertMk (medialRot M) (seq b) ≠ dartVertMk (medialRot M) (seq (b + L')) :=
    fun L' hpos hlt b hEq ↦ Nat.find_min hex hlt ⟨hpos, b, hEq⟩
  let γ : Fin L → D × Bool := fun i ↦ seq (a + i.val)
  have hγ_inj : Function.Injective (fun i : Fin L ↦ dartVertMk (medialRot M) (γ i)) := by
    intro i j hEq
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hLmin (j.val - i.val) (by omega) (by omega) (a + i.val) (by
        have hadd : a + i.val + (j.val - i.val) = a + j.val := by omega
        rw [hadd]; exact hEq)
    · exact hLmin (i.val - j.val) (by omega) (by omega) (a + j.val) (by
        have hadd : a + j.val + (i.val - j.val) = a + i.val := by omega
        rw [hadd]; exact hEq.symm)
  have hγ_step_lt : ∀ i : Fin L, i.val + 1 < L →
      γ (cycleNext i) = medialStep M (γ i) := fun i hi ↦ by
    have hnext : (cycleNext i).val = i.val + 1 := Nat.mod_eq_of_lt hi
    change seq (a + (cycleNext i).val) = medialStep M (seq (a + i.val))
    rw [hnext]
    simp only [seq, ← add_assoc, pow_succ', Perm.mul_apply]
  have hγ_step : ∀ i : Fin L,
      dartVertMk (medialRot M) (medialInv M (γ i)) =
        dartVertMk (medialRot M) (γ (cycleNext i)) := fun i ↦ by
    have hms : dartVertMk (medialRot M) (medialStep M (γ i)) =
        dartVertMk (medialRot M) (medialInv M (γ i)) :=
      dartVertMk_pow (medialRot M) 2 (medialInv M (γ i))
    by_cases hi : i.val + 1 < L
    · rw [hγ_step_lt i hi, hms]
    · have hlast : i.val + 1 = L := by omega
      have hnext0 : (cycleNext i).val = 0 := by dsimp only [cycleNext]; rw [hlast, Nat.mod_self]
      have hseq : medialStep M (γ i) = seq (a + L) := by
        change medialStep M (seq (a + i.val)) = seq (a + L)
        simp only [seq, ← Perm.mul_apply, ← pow_succ']
        congr 2; omega
      rw [← hms, hseq, ← ha]
      change dartVertMk (medialRot M) (seq a) =
          dartVertMk (medialRot M) (seq (a + (cycleNext i).val))
      rw [hnext0, add_zero]
  have hL3 : 3 ≤ L := by
    by_contra hlt3
    have hcases : L = 1 ∨ L = 2 := by omega
    rcases hcases with h1 | h2
    · have h0 := hγ_step (⟨0, by omega⟩ : Fin L)
      have hnext0 : cycleNext (⟨0, by omega⟩ : Fin L) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp only [cycleNext]; rw [h1])
      rw [hnext0] at h0
      exact medial_no_loops M _ (dartVertMk_eq_iff.mp h0.symm)
    · have h0 := hγ_step (⟨0, by omega⟩ : Fin L)
      have h1 := hγ_step (⟨1, by omega⟩ : Fin L)
      have hn0 : cycleNext (⟨0, by omega⟩ : Fin L) = ⟨1, by omega⟩ :=
        Fin.ext (by dsimp only [cycleNext]; rw [h2])
      have hn1 : cycleNext (⟨1, by omega⟩ : Fin L) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp only [cycleNext]; rw [h2])
      rw [hn0] at h0; rw [hn1] at h1
      have hpar := medial_no_parallel M
        (dartVertMk_eq_iff.mp h0)
        (by rw [medialInv_apply_self]; exact dartVertMk_eq_iff.mp h1.symm)
      have hms : γ ⟨1, by omega⟩ = medialStep M (γ ⟨0, by omega⟩) := by
        rw [← hn0]; exact hγ_step_lt ⟨0, by omega⟩ (show 0 + 1 < L by omega)
      rw [hms] at hpar
      exact medialStep_not_sameCycle_inv M (γ ⟨0, by omega⟩) ⟨1, by simpa using hpar.symm⟩
  -- Apply `simple_cycle_separates_medial` to `γ`
  obtain ⟨R, hRne, hRprop, _, _, hv_out, hturns, hpinch, _, _, hχR, _, _, hχC⟩ :=
    simple_cycle_separates_medial M ⟨hL3, hγ_inj, hγ_step⟩
  let : Finite (dartVert (medialRot M)) := Quotient.finite _
  have hstraight_pos : ∀ i : Fin L, i.val ≠ 0 →
      IsMedStraight M R (dartVertMk (medialRot M) (γ i)) := fun i hi ↦ by
    have hprev_lt : (cyclePrev i).val + 1 < L := by
      dsimp only [cyclePrev]
      have h1 : (i.val + L - 1) % L = i.val - 1 := by
        have : i.val + L - 1 = (i.val - 1) + L := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1]; omega
    have heq : γ i = (medialRot M ^ 2) (medialInv M (γ (cyclePrev i))) := by
      have h := hγ_step_lt (cyclePrev i) hprev_lt
      rw [cycleNext_cyclePrev] at h
      exact h
    exact (hturns i).2.1 heq
  have hnot_cr_of_ne0 : ∀ v : dartVert (medialRot M),
      v ≠ dartVertMk (medialRot M) (γ ⟨0, by omega⟩) →
      ¬ IsMedCorner M R v ∧ ¬ IsMedReflex M R v := by
    intro v hv
    by_cases hex : ∃ i : Fin L, dartVertMk (medialRot M) (γ i) = v
    · obtain ⟨i, rfl⟩ := hex
      have hi0 : i.val ≠ 0 := fun h0 ↦ hv (congrArg (fun j ↦ dartVertMk (medialRot M) (γ j))
        (Fin.ext h0))
      obtain ⟨p, hvp, hp0, hp1, hp2, hp3⟩ := hstraight_pos i hi0
      have hchar := medVert_char_pred M R p
      rw [← hvp, hchar.1, hchar.2.2.2]; constructor <;> tauto
    · push Not at hex
      obtain ⟨p, rfl⟩ := dartVert_exists_rep (medialRot M) v
      have hchar := medVert_char_pred M R p
      rcases hv_out _ hex with hint | hext
      · have h4 := (isMedInterior_iff_four M R p).mp hint
        rw [hchar.1, hchar.2.2.2]; constructor <;> tauto
      · have h4 := (isMedExterior_iff_four M R p).mp hext
        rw [hchar.1, hchar.2.2.2]; constructor <;> tauto
  have hcard_le1 : ∀ P : dartVert (medialRot M) → Prop,
      (∀ v, v ≠ dartVertMk (medialRot M) (γ ⟨0, by omega⟩) → ¬ P v) →
      ({v | P v} : Set _).ncard ≤ 1 := fun P hP ↦ by
    have hsub : ({v | P v} : Set _) ⊆ {dartVertMk (medialRot M) (γ ⟨0, by omega⟩)} :=
      fun v hv ↦ by
        by_contra hne; exact hP v hne hv
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
  -- Analyze the single possible turning vertex `v₀ = v(γ 0)`
  set q₀ := medialInv M (γ (cyclePrev ⟨0, by omega⟩))
  have hq0_sc : (medialRot M).SameCycle q₀ (γ ⟨0, by omega⟩) :=
    dartVertMk_eq_iff.mp (by rw [hγ_step (cyclePrev ⟨0, by omega⟩), cycleNext_cyclePrev])
  have h0_ne_q0 : γ ⟨0, by omega⟩ ≠ q₀ :=
    IsMedialSimpleCycle.ne_inv ⟨hL3, hγ_inj, hγ_step⟩ ⟨0, by omega⟩ _
  rcases (medialRot_orbit_eq M q₀ (γ ⟨0, by omega⟩)).mp hq0_sc with h0 | h1 | h2 | h3
  · exact absurd h0 h0_ne_q0
  · -- Right turn at `v₀`: `v₀` is reflex in `R`, so `medCompl M R` has 1 corner and 0 reflex!
    have hv0_ref : IsMedReflex M R (dartVertMk (medialRot M) (γ ⟨0, by omega⟩)) :=
      (hturns ⟨0, by omega⟩).2.2 h1
    have hcorn_R : cornerCount M R = 0 := by
      have hempty : ({v : dartVert (medialRot M) | IsMedCorner M R v} : Set _) = ∅ := by
        ext v; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
        by_cases hv : v = dartVertMk (medialRot M) (γ ⟨0, by omega⟩)
        · rw [hv]
          rcases hv0_ref with ⟨p, hvp, hp0, hp1, hp2, hp3⟩
          rw [← hvp, (medVert_char_pred M R p).1]; tauto
        · exact (hnot_cr_of_ne0 v hv).1
      rw [cornerCount_def, hempty, Set.ncard_empty]
    have href_R : reflexCount M R ≤ 1 := hcard_le1 _ fun v hv ↦ (hnot_cr_of_ne0 v hv).2
    have hC_ne : (medCompl M R).Nonempty := by
      by_contra hE
      rw [Finset.not_nonempty_iff_eq_empty] at hE
      apply hRprop
      ext f; simp only [mem_medAllFaces, iff_true]
      by_contra hnot
      have : f ∈ medCompl M R := (mem_medCompl M R f).mpr hnot
      rw [hE] at this; exact Finset.notMem_empty f this
    have hC_prop : medCompl M R ≠ medAllFaces M := fun hEq ↦ by
      obtain ⟨f, hf⟩ := hRne
      have : f ∈ medCompl M R := by rw [hEq]; exact mem_medAllFaces M f
      exact (mem_medCompl M R f).mp this hf
    have hgbC := discrete_gauss_bonnet M (medCompl M R)
    rw [cornerCount_compl, reflexCount_compl, pinchCount_compl, hpinch, hcorn_R, hχC] at hgbC
    refine ⟨medCompl M R, hC_ne, hC_prop, ?_, ?_, ?_⟩
    · exact ⟨by rw [reflexCount_compl, hcorn_R], by rw [pinchCount_compl, hpinch]⟩
    · rw [cornerCount_compl]; omega
    · rw [cornerCount_compl]; omega
  · -- Straight at `v₀`: `R` has 0 corners and 0 reflex!
    have hv0_str : IsMedStraight M R (dartVertMk (medialRot M) (γ ⟨0, by omega⟩)) :=
      (hturns ⟨0, by omega⟩).2.1 h2
    have href_R : reflexCount M R = 0 := by
      have hempty : ({v : dartVert (medialRot M) | IsMedReflex M R v} : Set _) = ∅ := by
        ext v; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
        by_cases hv : v = dartVertMk (medialRot M) (γ ⟨0, by omega⟩)
        · rw [hv]
          rcases hv0_str with ⟨p, hvp, hp0, hp1, hp2, hp3⟩
          rw [← hvp, (medVert_char_pred M R p).2.2.2]; tauto
        · exact (hnot_cr_of_ne0 v hv).2
      rw [reflexCount_def, hempty, Set.ncard_empty]
    have hcorn_R : cornerCount M R ≤ 1 := hcard_le1 _ fun v hv ↦ (hnot_cr_of_ne0 v hv).1
    have hgbR := discrete_gauss_bonnet M R
    rw [hpinch, href_R, hχR] at hgbR
    exact ⟨R, hRne, hRprop, ⟨href_R, hpinch⟩, by omega, by omega⟩
  · -- Left turn at `v₀`: `R` has 1 corner and 0 reflex!
    have hv0_cor : IsMedCorner M R (dartVertMk (medialRot M) (γ ⟨0, by omega⟩)) :=
      (hturns ⟨0, by omega⟩).1 h3
    have href_R : reflexCount M R = 0 := by
      have hempty : ({v : dartVert (medialRot M) | IsMedReflex M R v} : Set _) = ∅ := by
        ext v; simp only [Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
        by_cases hv : v = dartVertMk (medialRot M) (γ ⟨0, by omega⟩)
        · rw [hv]
          rcases hv0_cor with ⟨p, hvp, hp0, hp1, hp2, hp3⟩
          rw [← hvp, (medVert_char_pred M R p).2.2.2]; tauto
        · exact (hnot_cr_of_ne0 v hv).2
      rw [reflexCount_def, hempty, Set.ncard_empty]
    have hcorn_R : cornerCount M R ≤ 1 := hcard_le1 _ fun v hv ↦ (hnot_cr_of_ne0 v hv).1
    have hgbR := discrete_gauss_bonnet M R
    rw [hpinch, href_R, hχR] at hgbR
    exact ⟨R, hRne, hRprop, ⟨href_R, hpinch⟩, by omega, by omega⟩

end PolyhedralCycle

end SimpleGraph
