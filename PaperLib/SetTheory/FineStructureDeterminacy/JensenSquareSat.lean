module

public import PaperLib.SetTheory.FineStructureDeterminacy.JensenSquareHull

/-!
# Local $\Delta_0(A)$ Satisfaction and Formula Coding

This module supplies the coding and finitary satisfaction machinery needed to construct
Jensen's amenable reduct tower `reductTower β k` and prove $\Sigma_1$-soundness:

1. Hereditarily finite `ZFSet` coding of `Delta0A n` formulas (`Delta0A.toZFCode`), finite vector
   encoding (`ZFSet.encodeVec`), and ordinal-list / vector tuple encoding (`ZFSet.ordListToTuple`,
   `ZFSet.vecToTuple`), plus preservation under `IsSigma1EmbA`.
2. Local `Delta0A` satisfaction witnesses (`ZFSet.IsLocalSat`, `ZFSet.isD0_isLocalSat`,
   `ZFSet.isLocalSat_sound`, `ZFSet.exists_isLocalSat`): a single `Delta0A` formula that uniformly
   evaluates all `Delta0A n` formulas on any transitive `u ∈ jensen ρ` for every amenable
   `⟨jensen ρ, A⟩` (including `ρ = 1` and successor levels).
-/

@[expose] public section

universe u

open scoped Cardinal FirstOrder Ordinal
open Cardinal FirstOrder FirstOrder.Language Order Ordinal

namespace ZFSet

/-! ### 1. ZFSet Coding of `Delta0A`, Finite Vectors, and Ordinal Lists -/

/-- Canonical hereditarily finite `ZFSet` code for a `Delta0A n` formula. -/
noncomputable def Delta0A.toZFCode : {n : ℕ} → Delta0A n → ZFSet.{u}
  | _, .falsum => pair (natZF 0) ∅
  | _, .eq i j => pair (natZF 1) (pair (natZF i.val) (natZF j.val))
  | _, .mem i j => pair (natZF 2) (pair (natZF i.val) (natZF j.val))
  | _, .pred i => pair (natZF 3) (natZF i.val)
  | _, .imp φ₁ φ₂ => pair (natZF 4) (pair φ₁.toZFCode φ₂.toZFCode)
  | _, .bdAll b ψ => pair (natZF 5) (pair (natZF b.val) ψ.toZFCode)

theorem natZF_mem_jensen {ρ : Ordinal.{u}} (hρ : 0 < ρ) (n : ℕ) :
    natZF.{u} n ∈ jensen ρ :=
  (isRudClosedSet_jensen_of_pos hρ).natCast_toZFSet_mem n

theorem Delta0A.toZFCode_mem_jensen {ρ : Ordinal.{u}} (hρ : 0 < ρ) :
    ∀ {n : ℕ} (φ : Delta0A n), φ.toZFCode.{u} ∈ jensen ρ := by
  have hrc := isRudClosedSet_jensen_of_pos hρ
  intro n φ
  induction φ with
  | falsum => exact hrc.pair_mem (natZF_mem_jensen hρ 0) hrc.empty_mem
  | eq i j =>
    exact hrc.pair_mem (natZF_mem_jensen hρ 1)
      (hrc.pair_mem (natZF_mem_jensen hρ i.val) (natZF_mem_jensen hρ j.val))
  | mem i j =>
    exact hrc.pair_mem (natZF_mem_jensen hρ 2)
      (hrc.pair_mem (natZF_mem_jensen hρ i.val) (natZF_mem_jensen hρ j.val))
  | pred i => exact hrc.pair_mem (natZF_mem_jensen hρ 3) (natZF_mem_jensen hρ i.val)
  | imp _ _ ih₁ ih₂ => exact hrc.pair_mem (natZF_mem_jensen hρ 4) (hrc.pair_mem ih₁ ih₂)
  | bdAll b _ ih =>
    exact hrc.pair_mem (natZF_mem_jensen hρ 5) (hrc.pair_mem (natZF_mem_jensen hρ b.val) ih)

theorem Delta0A.toZFCode_injective :
    ∀ {n : ℕ} {φ₁ φ₂ : Delta0A n}, φ₁.toZFCode.{u} = φ₂.toZFCode.{u} → φ₁ = φ₂ := by
  intro n φ₁
  induction φ₁ with
  | falsum =>
    intro φ₂ h
    cases φ₂ <;> simp only [Delta0A.toZFCode, pair_inj, natZF_inj] at h
    · rfl
    all_goals omega
  | eq i₁ j₁ =>
    intro φ₂ h
    cases φ₂ with
    | eq i₂ j₂ =>
      simp only [Delta0A.toZFCode, pair_inj, natZF_inj] at h
      rw [Fin.ext h.2.1, Fin.ext h.2.2]
    | _ => simp only [Delta0A.toZFCode, pair_inj, natZF_inj] at h; omega
  | mem i₁ j₁ =>
    intro φ₂ h
    cases φ₂ with
    | mem i₂ j₂ =>
      simp only [Delta0A.toZFCode, pair_inj, natZF_inj] at h
      rw [Fin.ext h.2.1, Fin.ext h.2.2]
    | _ => simp only [Delta0A.toZFCode, pair_inj, natZF_inj] at h; omega
  | pred i₁ =>
    intro φ₂ h
    cases φ₂ with
    | pred i₂ =>
      simp only [Delta0A.toZFCode, pair_inj, natZF_inj] at h
      rw [Fin.ext h.2]
    | _ => simp only [Delta0A.toZFCode, pair_inj, natZF_inj] at h; omega
  | imp a₁ b₁ iha ihb =>
    intro φ₂ h
    cases φ₂ with
    | imp a₂ b₂ =>
      simp only [Delta0A.toZFCode, pair_inj] at h
      rw [iha h.2.1, ihb h.2.2]
    | _ => simp only [Delta0A.toZFCode, pair_inj, natZF_inj] at h; omega
  | bdAll b₁ ψ₁ ih =>
    intro φ₂ h
    cases φ₂ with
    | bdAll b₂ ψ₂ =>
      simp only [Delta0A.toZFCode, pair_inj, natZF_inj] at h
      rw [Fin.ext h.2.1, ih h.2.2]
    | _ => simp only [Delta0A.toZFCode, pair_inj, natZF_inj] at h; omega

/-- Finite function encoding of a vector `xs : Fin n → ZFSet.{u}`. -/
noncomputable def encodeVec {n : ℕ} (xs : Fin n → ZFSet.{u}) : ZFSet.{u} :=
  ⋃ i : Fin n, ({pair (natZF.{u} i.val) (xs i)} : ZFSet.{u})

theorem mem_encodeVec_iff {n : ℕ} (xs : Fin n → ZFSet.{u}) (p : ZFSet.{u}) :
    p ∈ encodeVec xs ↔ ∃ i : Fin n, p = pair (natZF.{u} i.val) (xs i) := by
  simp [encodeVec]

theorem pair_natZF_mem_encodeVec {n : ℕ} (xs : Fin n → ZFSet.{u}) (i : Fin n) (v : ZFSet.{u}) :
    pair (natZF.{u} i.val) v ∈ encodeVec xs ↔ v = xs i := by
  rw [mem_encodeVec_iff]
  constructor
  · rintro ⟨j, hj⟩
    rw [pair_inj, natZF_inj] at hj
    have hji : i = j := Fin.ext hj.1
    subst hji
    exact hj.2
  · rintro rfl
    exact ⟨i, rfl⟩

theorem encodeVec_zero (xs : Fin 0 → ZFSet.{u}) : encodeVec xs = ∅ := by
  ext p
  simp only [mem_encodeVec_iff, notMem_empty, iff_false, not_exists]
  exact fun i ↦ Fin.elim0 i

theorem encodeVec_snoc {n : ℕ} (xs : Fin n → ZFSet.{u}) (z : ZFSet.{u}) :
    encodeVec (Fin.snoc xs z) = insert (pair (natZF.{u} n) z) (encodeVec xs) := by
  ext p
  simp only [mem_encodeVec_iff, mem_insert_iff]
  constructor
  · rintro ⟨i, rfl⟩
    cases i using Fin.lastCases with
    | last => exact Or.inl (by simp)
    | cast j => exact Or.inr ⟨j, by simp⟩
  · rintro (rfl | ⟨j, rfl⟩)
    · exact ⟨Fin.last n, by simp⟩
    · exact ⟨j.castSucc, by simp⟩

theorem encodeVec_mem_jensen {ρ : Ordinal.{u}} (hρ : 0 < ρ) :
    ∀ {n : ℕ} (xs : Fin n → ZFSet.{u}), (∀ i, xs i ∈ jensen ρ) → encodeVec xs ∈ jensen ρ := by
  have hrc := isRudClosedSet_jensen_of_pos hρ
  intro n
  induction n with
  | zero => intro xs _; rw [encodeVec_zero]; exact hrc.empty_mem
  | succ n ih =>
    intro xs hxs
    have hEq : xs = Fin.snoc (fun i : Fin n ↦ xs i.castSucc) (xs (Fin.last n)) := by
      funext i; cases i using Fin.lastCases <;> simp
    rw [hEq, encodeVec_snoc]
    exact hrc.insert_mem (hrc.pair_mem (natZF_mem_jensen hρ n) (hxs (Fin.last n)))
      (ih _ fun i ↦ hxs i.castSucc)

/-- Right-nested ordered-pair tuple encoding a list of ordinals. -/
noncomputable def ordListToTuple : List Ordinal.{u} → ZFSet.{u}
  | [] => ∅
  | a :: l => pair a.toZFSet (ordListToTuple l)

@[simp] theorem ordListToTuple_nil : ordListToTuple ([] : List Ordinal.{u}) = ∅ := rfl

@[simp] theorem ordListToTuple_cons (a : Ordinal.{u}) (l : List Ordinal.{u}) :
    ordListToTuple (a :: l) = pair a.toZFSet (ordListToTuple l) := rfl

theorem ordListToTuple_mem_jensen {ρ : Ordinal.{u}} (hρ : 0 < ρ) {p : List Ordinal.{u}}
    (hp : ∀ o ∈ p, o < Ordinal.omega0 * ρ) : ordListToTuple p ∈ jensen ρ := by
  have hrc := isRudClosedSet_jensen_of_pos hρ
  induction p with
  | nil => exact hrc.empty_mem
  | cons a l ih =>
    exact hrc.pair_mem (toZFSet_mem_jensen_iff.mpr (hp a (List.mem_cons_self ..)))
      (ih fun o ho ↦ hp o (List.mem_cons_of_mem a ho))

/-- Right-nested ordered-pair tuple encoding a vector `xs : Fin n → ZFSet.{u}`. -/
noncomputable def vecToTuple : {n : ℕ} → (Fin n → ZFSet.{u}) → ZFSet.{u}
  | 0, _ => ∅
  | _ + 1, xs => pair (xs 0) (vecToTuple (fun i ↦ xs i.succ))

@[simp] theorem vecToTuple_zero (xs : Fin 0 → ZFSet.{u}) : vecToTuple xs = ∅ := rfl

@[simp] theorem vecToTuple_succ {n : ℕ} (xs : Fin (n + 1) → ZFSet.{u}) :
    vecToTuple xs = pair (xs 0) (vecToTuple (fun i ↦ xs i.succ)) := rfl

theorem vecToTuple_mem_jensen {ρ : Ordinal.{u}} (hρ : 0 < ρ) :
    ∀ {n : ℕ} (xs : Fin n → ZFSet.{u}), (∀ i, xs i ∈ jensen ρ) → vecToTuple xs ∈ jensen ρ := by
  have hrc := isRudClosedSet_jensen_of_pos hρ
  intro n
  induction n with
  | zero => intro _ _; exact hrc.empty_mem
  | succ n ih =>
    intro xs hxs
    exact hrc.pair_mem (hxs 0) (ih _ fun i ↦ hxs i.succ)

/-! ### 2. Preservation Lemmas for `IsSigma1EmbA` -/

theorem IsSigma1EmbA.map_empty {ρ0 ρ : Ordinal.{u}} {A0 A : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hρ0 : 0 < ρ0) (hπ : IsSigma1EmbA ρ0 A0 ρ A π) :
    π ∅ = ∅ := by
  have h0 : (∅ : ZFSet.{u}) ∈ jensen ρ0 := (isRudClosedSet_jensen_of_pos hρ0).empty_mem
  have hEq : (Delta0A.bdAll (0 : Fin 1) Delta0A.falsum).Eval A0 ![∅] := by simp
  have hEq' := (hπ.eval_delta0 hρ0 (Delta0A.bdAll (0 : Fin 1) Delta0A.falsum) (xs := ![∅])
    (fun i ↦ by match i with | 0 => exact h0)).mp hEq
  ext z
  simp only [notMem_empty, iff_false]
  exact fun hz ↦ hEq' z hz

theorem IsSigma1EmbA.map_insert {ρ0 ρ : Ordinal.{u}} {A0 A : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hρ0 : 0 < ρ0) (hπ : IsSigma1EmbA ρ0 A0 ρ A π)
    {x y : ZFSet.{u}} (hx : x ∈ jensen ρ0) (hy : y ∈ jensen ρ0) :
    π (insert x y) = insert (π x) (π y) := by
  have hxy : insert x y ∈ jensen ρ0 := (isRudClosedSet_jensen_of_pos hρ0).insert_mem hx hy
  obtain ⟨φ, hφ⟩ := Delta0A.exists_delta0A_of_isD0 isD0_eq_insert
  have h1 : φ.Eval A0 ![insert x y, x, y] := (hφ A0 _).mpr rfl
  have h2 := (hπ.eval_delta0 hρ0 φ (xs := ![insert x y, x, y])
    (fun i ↦ by match i with | 0 => exact hxy | 1 => exact hx | 2 => exact hy)).mp h1
  exact (hφ A _).mp h2

theorem IsSigma1EmbA.map_pair {ρ0 ρ : Ordinal.{u}} {A0 A : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hρ0 : 0 < ρ0) (hπ : IsSigma1EmbA ρ0 A0 ρ A π)
    {x y : ZFSet.{u}} (hx : x ∈ jensen ρ0) (hy : y ∈ jensen ρ0) :
    π (pair x y) = pair (π x) (π y) := by
  have hxy : pair x y ∈ jensen ρ0 := (isRudClosedSet_jensen_of_pos hρ0).pair_mem hx hy
  have h1 : d0AEqPair.Eval A0 ![pair x y, x, y] := (eval_d0A_eq_pair A0).mpr rfl
  have h2 := (hπ.eval_delta0 hρ0 d0AEqPair (xs := ![pair x y, x, y])
    (fun i ↦ by match i with | 0 => exact hxy | 1 => exact hx | 2 => exact hy)).mp h1
  have hvec : π ∘ ![pair x y, x, y] = ![π (pair x y), π x, π y] := funext fun i ↦ by
    match i with | 0 => rfl | 1 => rfl | 2 => rfl
  rw [hvec] at h2
  exact (eval_d0A_eq_pair A).mp h2

theorem IsSigma1EmbA.map_natZF {ρ0 ρ : Ordinal.{u}} {A0 A : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hρ0 : 0 < ρ0) (hπ : IsSigma1EmbA ρ0 A0 ρ A π) :
    ∀ n : ℕ, π (natZF.{u} n) = natZF.{u} n := by
  intro n
  induction n with
  | zero => rw [natZF_zero]; exact hπ.map_empty hρ0
  | succ n ih =>
    rw [natZF_succ, hπ.map_insert hρ0 (natZF_mem_jensen hρ0 n) (natZF_mem_jensen hρ0 n), ih]

theorem IsSigma1EmbA.map_toZFCode {ρ0 ρ : Ordinal.{u}} {A0 A : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hρ0 : 0 < ρ0) (hπ : IsSigma1EmbA ρ0 A0 ρ A π) :
    ∀ {n : ℕ} (φ : Delta0A n), π φ.toZFCode = φ.toZFCode := by
  have hrc := isRudClosedSet_jensen_of_pos hρ0
  intro n φ
  induction φ with
  | falsum =>
    simp only [Delta0A.toZFCode]
    rw [hπ.map_pair hρ0 (natZF_mem_jensen hρ0 0) hrc.empty_mem,
      hπ.map_natZF hρ0 0, hπ.map_empty hρ0]
  | eq i j =>
    simp only [Delta0A.toZFCode]
    rw [hπ.map_pair hρ0 (natZF_mem_jensen hρ0 1)
        (hrc.pair_mem (natZF_mem_jensen hρ0 i.val) (natZF_mem_jensen hρ0 j.val)),
      hπ.map_pair hρ0 (natZF_mem_jensen hρ0 i.val) (natZF_mem_jensen hρ0 j.val),
      hπ.map_natZF hρ0 1, hπ.map_natZF hρ0 i.val, hπ.map_natZF hρ0 j.val]
  | mem i j =>
    simp only [Delta0A.toZFCode]
    rw [hπ.map_pair hρ0 (natZF_mem_jensen hρ0 2)
        (hrc.pair_mem (natZF_mem_jensen hρ0 i.val) (natZF_mem_jensen hρ0 j.val)),
      hπ.map_pair hρ0 (natZF_mem_jensen hρ0 i.val) (natZF_mem_jensen hρ0 j.val),
      hπ.map_natZF hρ0 2, hπ.map_natZF hρ0 i.val, hπ.map_natZF hρ0 j.val]
  | pred i =>
    simp only [Delta0A.toZFCode]
    rw [hπ.map_pair hρ0 (natZF_mem_jensen hρ0 3) (natZF_mem_jensen hρ0 i.val),
      hπ.map_natZF hρ0 3, hπ.map_natZF hρ0 i.val]
  | imp φ₁ φ₂ ih₁ ih₂ =>
    simp only [Delta0A.toZFCode]
    rw [hπ.map_pair hρ0 (natZF_mem_jensen hρ0 4)
        (hrc.pair_mem (φ₁.toZFCode_mem_jensen hρ0) (φ₂.toZFCode_mem_jensen hρ0)),
      hπ.map_pair hρ0 (φ₁.toZFCode_mem_jensen hρ0) (φ₂.toZFCode_mem_jensen hρ0),
      hπ.map_natZF hρ0 4, ih₁, ih₂]
  | bdAll b ψ ih =>
    simp only [Delta0A.toZFCode]
    rw [hπ.map_pair hρ0 (natZF_mem_jensen hρ0 5)
        (hrc.pair_mem (natZF_mem_jensen hρ0 b.val) (ψ.toZFCode_mem_jensen hρ0)),
      hπ.map_pair hρ0 (natZF_mem_jensen hρ0 b.val) (ψ.toZFCode_mem_jensen hρ0),
      hπ.map_natZF hρ0 5, hπ.map_natZF hρ0 b.val, ih]

theorem IsSigma1EmbA.map_vecToTuple {ρ0 ρ : Ordinal.{u}} {A0 A : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hρ0 : 0 < ρ0) (hπ : IsSigma1EmbA ρ0 A0 ρ A π) :
    ∀ {n : ℕ} (xs : Fin n → ZFSet.{u}), (∀ i, xs i ∈ jensen ρ0) →
      π (vecToTuple xs) = vecToTuple (π ∘ xs) := by
  intro n
  induction n with
  | zero => intro xs _; exact hπ.map_empty hρ0
  | succ n ih =>
    intro xs hxs
    simp only [vecToTuple]
    rw [hπ.map_pair hρ0 (hxs 0) (vecToTuple_mem_jensen hρ0 _ fun i ↦ hxs i.succ),
      ih _ fun i ↦ hxs i.succ]
    rfl

theorem IsSigma1EmbA.map_ordListToTuple {ρ0 ρ : Ordinal.{u}} {A0 A : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hρ0 : 0 < ρ0) (hπ : IsSigma1EmbA ρ0 A0 ρ A π)
    {p0 p : List Ordinal.{u}} (hp0 : ∀ o ∈ p0, o < Ordinal.omega0 * ρ0)
    (hmap : p0.map (fun o ↦ π o.toZFSet) = p.map Ordinal.toZFSet) :
    π (ordListToTuple p0) = ordListToTuple p := by
  induction p0 generalizing p with
  | nil =>
    cases p with
    | nil => exact hπ.map_empty hρ0
    | cons _ _ => simp at hmap
  | cons a l ih =>
    cases p with
    | nil => simp at hmap
    | cons b l' =>
      simp only [List.map_cons, List.cons.injEq] at hmap
      simp only [ordListToTuple]
      rw [hπ.map_pair hρ0 (toZFSet_mem_jensen_iff.mpr (hp0 a (List.mem_cons_self ..)))
          (ordListToTuple_mem_jensen hρ0 fun o ho ↦ hp0 o (List.mem_cons_of_mem a ho)),
        hmap.1, ih (fun o ho ↦ hp0 o (List.mem_cons_of_mem a ho)) hmap.2]

theorem IsSigma1EmbA.map_isOrdinal {ρ0 ρ : Ordinal.{u}} {A0 A : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hρ0 : 0 < ρ0) (hπ : IsSigma1EmbA ρ0 A0 ρ A π)
    {ξ : Ordinal.{u}} (hξ : ξ < Ordinal.omega0 * ρ0) :
    ∃ η < Ordinal.omega0 * ρ, π ξ.toZFSet = η.toZFSet := by
  have hξJ : ξ.toZFSet ∈ jensen ρ0 := toZFSet_mem_jensen_iff.mpr hξ
  have h1 : d0AIsOrdinal.Eval A0 ![ξ.toZFSet] := (eval_d0A_isOrdinal A0).mpr (isOrdinal_toZFSet ξ)
  have h2 := (hπ.eval_delta0 hρ0 d0AIsOrdinal (xs := ![ξ.toZFSet])
    (fun i ↦ by match i with | 0 => exact hξJ)).mp h1
  have hvec : π ∘ ![ξ.toZFSet] = ![π ξ.toZFSet] := funext fun i ↦ by match i with | 0 => rfl
  rw [hvec] at h2
  have hOrd : (π ξ.toZFSet).IsOrdinal := (eval_d0A_isOrdinal A).mp h2
  have hη : π ξ.toZFSet = (π ξ.toZFSet).rank.toZFSet := hOrd.toZFSet_rank_eq.symm
  have hηJ : (π ξ.toZFSet).rank.toZFSet ∈ jensen ρ := hη ▸ hπ.1 _ hξJ
  exact ⟨(π ξ.toZFSet).rank, toZFSet_mem_jensen_iff.mp hηJ, hη⟩

theorem IsSigma1EmbA.ord_le_map {ρ0 ρ : Ordinal.{u}} {A0 A : Set ZFSet.{u}}
    {π : ZFSet.{u} → ZFSet.{u}} (hρ0 : 0 < ρ0) (hπ : IsSigma1EmbA ρ0 A0 ρ A π)
    {ξ η : Ordinal.{u}} (hξ : ξ < Ordinal.omega0 * ρ0) (hπξ : π ξ.toZFSet = η.toZFSet) :
    ξ ≤ η := by
  exact WellFoundedLT.induction (motive := fun ξ ↦ ξ < Ordinal.omega0 * ρ0 →
      ∀ η, π ξ.toZFSet = η.toZFSet → ξ ≤ η) ξ (fun ξ ih hξlt η hπξ ↦ by
    by_contra hlt
    have hηξ : η < ξ := lt_of_not_ge hlt
    obtain ⟨η', _, hπη'⟩ := hπ.map_isOrdinal hρ0 (lt_trans hηξ hξlt)
    have hle : η ≤ η' := ih η hηξ (lt_trans hηξ hξlt) η' hπη'
    have hmem : η.toZFSet ∈ ξ.toZFSet := Ordinal.toZFSet_mem_toZFSet_iff.mpr hηξ
    have hmem' : π η.toZFSet ∈ π ξ.toZFSet :=
      (hπ.mem_iff hρ0 (toZFSet_mem_jensen_iff.mpr (lt_trans hηξ hξlt))
        (toZFSet_mem_jensen_iff.mpr hξlt)).mp hmem
    rw [hπη', hπξ, Ordinal.toZFSet_mem_toZFSet_iff] at hmem'
    exact not_lt_of_ge hle hmem') hξ η hπξ

/-! ### 3. Local `Delta0A` Satisfaction Witnesses -/

/-- Set of all encoded `k`-tuples with entries in `u`. -/
noncomputable def finSeqsOfLen : ℕ → ZFSet.{u} → ZFSet.{u}
  | 0, _ => {∅}
  | k + 1, u =>
    ⋃ t : finSeqsOfLen k u, ⋃ y : u, ({insert (pair (natZF.{u} k) y.val) t.val} : ZFSet.{u})

theorem mem_finSeqsOfLen_iff {u : ZFSet.{u}} :
    ∀ (k : ℕ) (s : ZFSet.{u}), s ∈ finSeqsOfLen k u ↔
      ∃ xs : Fin k → ZFSet.{u}, (∀ i, xs i ∈ u) ∧ s = encodeVec xs := by
  intro k
  induction k with
  | zero =>
    intro s
    simp only [finSeqsOfLen, mem_singleton]
    exact ⟨fun h ↦ ⟨Fin.elim0, fun i ↦ Fin.elim0 i, h.trans (encodeVec_zero _).symm⟩,
      fun ⟨xs, _, hs⟩ ↦ hs.trans (encodeVec_zero xs)⟩
  | succ k ih =>
    intro s
    simp only [finSeqsOfLen, mem_iUnion, mem_singleton]
    constructor
    · rintro ⟨⟨t, ht⟩, ⟨y, hy⟩, rfl⟩
      obtain ⟨xs, hxs, rfl⟩ := (ih t).mp ht
      refine ⟨Fin.snoc xs y, fun i ↦ ?_, (encodeVec_snoc xs y).symm⟩
      cases i using Fin.lastCases with
      | last => simpa using hy
      | cast j => simpa using hxs j
    · rintro ⟨xs, hxs, rfl⟩
      have hEq : xs = Fin.snoc (fun i : Fin k ↦ xs i.castSucc) (xs (Fin.last k)) := by
        funext i; cases i using Fin.lastCases <;> simp
      refine ⟨⟨encodeVec (fun i : Fin k ↦ xs i.castSucc),
        (ih _).mpr ⟨_, fun i ↦ hxs i.castSucc, rfl⟩⟩, ⟨xs (Fin.last k), hxs (Fin.last k)⟩, ?_⟩
      rw [← encodeVec_snoc, ← hEq]

theorem finSeqsOfLen_mem_jensen {ρ : Ordinal.{u}} (hρ : 0 < ρ) {u : ZFSet.{u}}
    (hu : u ∈ jensen ρ) : ∀ k : ℕ, finSeqsOfLen k u ∈ jensen ρ := by
  have hrc := isRudClosedSet_jensen_of_pos hρ
  intro k
  induction k with
  | zero => exact hrc.singleton_mem hrc.empty_mem
  | succ k ih =>
    have hBody : IsRudimentary (fun ws : Fin 2 → ZFSet.{u} ↦
        ({insert (pair (natZF.{u} k) (ws 0)) (ws 1)} : ZFSet.{u})) :=
      ((((isRudimentary_constNatOrdinal 2 k).pair (IsRudimentary.proj 0)).insert
        (IsRudimentary.proj 1)).singleton).congr fun _ ↦ rfl
    have hInner : IsRudimentary (fun ws : Fin 2 → ZFSet.{u} ↦
        ⋃ y : ws 0, ({insert (pair (natZF.{u} k) y.val) (ws 1)} : ZFSet.{u})) :=
      hBody.biUnion.congr fun _ ↦ rfl
    have hOuter : IsRudimentary (fun vs : Fin 2 → ZFSet.{u} ↦
        ⋃ t : vs 0, ⋃ y : vs 1, ({insert (pair (natZF.{u} k) y.val) t.val} : ZFSet.{u})) :=
      (hInner.reindex ![1, 0]).biUnion.congr fun _ ↦ rfl
    exact hrc hOuter ![finSeqsOfLen k u, u]
      (fun i ↦ by match i with | 0 => exact ih | 1 => exact hu)

/-- `Delta0A 2` formula expressing `a = u.sep (· ∈ A)`. -/
def d0AEqSepA : Delta0A 2 :=
  (Delta0A.bdAll (1 : Fin 2) ((Delta0A.mem 2 0).and (Delta0A.pred 2))).and
    (Delta0A.bdAll (0 : Fin 2) (Delta0A.imp (Delta0A.pred 2) (Delta0A.mem 2 1)))

theorem eval_d0A_eq_sepA (A : Set ZFSet.{u}) (u a : ZFSet.{u}) :
    d0AEqSepA.Eval A ![u, a] ↔ a = u.sep (· ∈ A) := by
  simp only [d0AEqSepA, Delta0A.eval_and, Delta0A.eval_bdAll, Delta0A.eval_mem,
    Delta0A.eval_pred, Delta0A.eval_imp]
  constructor
  · rintro ⟨h1, h2⟩
    ext t; simp only [mem_sep]
    exact ⟨fun ht ↦ h1 t ht, fun ⟨htu, htA⟩ ↦ h2 t htu htA⟩
  · rintro rfl
    exact ⟨fun t ht ↦ mem_sep.mp ht, fun t htu htA ↦ mem_sep.mpr ⟨htu, htA⟩⟩

/-- Flat local Tarski satisfaction witness predicate `IsLocalSat u a D F T`. -/
def IsLocalSat (u a D F T : ZFSet.{u}) : Prop :=
  (∀ p₁ ∈ D, ∀ k Dn, p₁ = pair k Dn →
    ∀ p₂ ∈ D, ∀ k1 Dn1, p₂ = pair k1 Dn1 →
      (k1 = k → Dn1 = Dn) ∧
      (k1 = insert k k → ∀ t ∈ Dn, ∀ y ∈ u, ∃ t' ∈ Dn1, IsExt t k y t')) ∧
  (∀ ck ∈ F, ∀ c k, ck = pair c k →
    ∃ p ∈ D, ∃ k' Dn, p = pair k' Dn ∧ k' = k ∧
      ((∃ tag pl, c = pair tag pl ∧ tag = natZF.{u} 0 ∧ pl = ∅ ∧
          ∀ t ∈ Dn, ¬ pair ck t ∈ T) ∨
       (∃ tag pl, c = pair tag pl ∧ tag = natZF.{u} 1 ∧
          ∃ i j, pl = pair i j ∧
          ∀ t ∈ Dn, pair ck t ∈ T ↔ ∃ v ∈ u, pair i v ∈ t ∧ pair j v ∈ t) ∨
       (∃ tag pl, c = pair tag pl ∧ tag = natZF.{u} 2 ∧
          ∃ i j, pl = pair i j ∧
          ∀ t ∈ Dn, pair ck t ∈ T ↔
            ∃ v₁ ∈ u, ∃ v₂ ∈ u, pair i v₁ ∈ t ∧ pair j v₂ ∈ t ∧ v₁ ∈ v₂) ∨
       (∃ tag i, c = pair tag i ∧ tag = natZF.{u} 3 ∧
          ∀ t ∈ Dn, pair ck t ∈ T ↔ ∃ v ∈ a, pair i v ∈ t) ∨
       (∃ tag pl, c = pair tag pl ∧ tag = natZF.{u} 4 ∧
          ∃ c₁ c₂, pl = pair c₁ c₂ ∧ pair c₁ k ∈ F ∧ pair c₂ k ∈ F ∧
          ∀ t ∈ Dn, pair ck t ∈ T ↔ (pair (pair c₁ k) t ∈ T → pair (pair c₂ k) t ∈ T)) ∨
       (∃ tag pl, c = pair tag pl ∧ tag = natZF.{u} 5 ∧
          ∃ b c₁, pl = pair b c₁ ∧
          ∃ p2 ∈ D, ∃ k1 Dn1, p2 = pair k1 Dn1 ∧ k1 = insert k k ∧ pair c₁ k1 ∈ F ∧
          ∀ t ∈ Dn, pair ck t ∈ T ↔
            ∀ vb ∈ u, pair b vb ∈ t →
              ∀ y ∈ vb, ∀ t' ∈ Dn1, IsExt t k y t' → pair (pair c₁ k1) t' ∈ T)))

private theorem isD0_pair_pair_mem :
    IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦ pair (pair (xs 0) (xs 1)) (xs 2) ∈ xs 3) := by
  have h1 := IsD0.bdEx (n := 4) 3 <| IsD0.bdEx_eq_pair 0 <|
    (isD0_eq_pair.relabel ![0, 3, 4]).and (IsD0.of_eq 1 5)
  exact IsD0.congr (fun xs ↦ by
    constructor
    · intro h; exact ⟨_, h, pair (xs 0) (xs 1), xs 2, rfl, rfl, rfl⟩
    · rintro ⟨p, hp, q, r, hpq, hq, hr⟩
      change p = pair q r at hpq
      change q = pair (xs 0) (xs 1) at hq
      change r = xs 2 at hr
      rw [hpq, hq, hr] at hp
      exact hp) h1

theorem isD0_isLocalSat :
    IsD0 5 (fun xs : Fin 5 → ZFSet.{u} ↦ IsLocalSat (xs 0) (xs 1) (xs 2) (xs 3) (xs 4)) := by
  have hPart1 : IsD0 5 (fun xs : Fin 5 → ZFSet.{u} ↦
      ∀ p₁ ∈ xs 2, ∀ k Dn, p₁ = pair k Dn →
        ∀ p₂ ∈ xs 2, ∀ k1 Dn1, p₂ = pair k1 Dn1 →
          (k1 = k → Dn1 = Dn) ∧
          (k1 = insert k k → ∀ t ∈ Dn, ∀ y ∈ xs 0, ∃ t' ∈ Dn1, IsExt t k y t')) :=
    IsD0.bdAll (n := 5) 2 <| IsD0.bdAll_eq_pair 0 <|
      IsD0.bdAll 5 <| IsD0.bdAll_eq_pair 0 <|
        ((IsD0.of_eq 0 3).imp (IsD0.of_eq 1 4)).and <|
        (isD0_eq_insert.relabel ![0, 3, 3]).imp <|
          IsD0.bdAll 4 <| IsD0.bdAll 7 <| IsD0.bdEx 3 <|
            isD0_isExt.relabel ![2, 6, 1, 0]
  have hPart2 : IsD0 5 (fun xs : Fin 5 → ZFSet.{u} ↦
      ∀ ck ∈ xs 3, ∀ c k, ck = pair c k →
        ∃ p ∈ xs 2, ∃ k' Dn, p = pair k' Dn ∧ k' = k ∧
          ((∃ tag pl, c = pair tag pl ∧ tag = natZF.{u} 0 ∧ pl = ∅ ∧
              ∀ t ∈ Dn, ¬ pair ck t ∈ xs 4) ∨
           (∃ tag pl, c = pair tag pl ∧ tag = natZF.{u} 1 ∧
              ∃ i j, pl = pair i j ∧
              ∀ t ∈ Dn, pair ck t ∈ xs 4 ↔ ∃ v ∈ xs 0, pair i v ∈ t ∧ pair j v ∈ t) ∨
           (∃ tag pl, c = pair tag pl ∧ tag = natZF.{u} 2 ∧
              ∃ i j, pl = pair i j ∧
              ∀ t ∈ Dn, pair ck t ∈ xs 4 ↔
                ∃ v₁ ∈ xs 0, ∃ v₂ ∈ xs 0, pair i v₁ ∈ t ∧ pair j v₂ ∈ t ∧ v₁ ∈ v₂) ∨
           (∃ tag i, c = pair tag i ∧ tag = natZF.{u} 3 ∧
              ∀ t ∈ Dn, pair ck t ∈ xs 4 ↔ ∃ v ∈ xs 1, pair i v ∈ t) ∨
           (∃ tag pl, c = pair tag pl ∧ tag = natZF.{u} 4 ∧
              ∃ c₁ c₂, pl = pair c₁ c₂ ∧ pair c₁ k ∈ xs 3 ∧ pair c₂ k ∈ xs 3 ∧
              ∀ t ∈ Dn, pair ck t ∈ xs 4 ↔
                (pair (pair c₁ k) t ∈ xs 4 → pair (pair c₂ k) t ∈ xs 4)) ∨
           (∃ tag pl, c = pair tag pl ∧ tag = natZF.{u} 5 ∧
              ∃ b c₁, pl = pair b c₁ ∧
              ∃ p2 ∈ xs 2, ∃ k1 Dn1, p2 = pair k1 Dn1 ∧ k1 = insert k k ∧ pair c₁ k1 ∈ xs 3 ∧
              ∀ t ∈ Dn, pair ck t ∈ xs 4 ↔
                ∀ vb ∈ xs 0, pair b vb ∈ t →
                  ∀ y ∈ vb, ∀ t' ∈ Dn1, IsExt t k y t' → pair (pair c₁ k1) t' ∈ xs 4))) := by
    have hc0 : IsD0 11 (fun ys : Fin 11 → ZFSet.{u} ↦
        ∃ tag pl, ys 3 = pair tag pl ∧ tag = natZF.{u} 0 ∧ pl = ∅ ∧
          ∀ t ∈ ys 1, ¬ pair (ys 5) t ∈ ys 10) :=
      IsD0.bdEx_eq_pair 3 <|
        ((isD0_eq_natZF 0).relabel ![0]).and <|
        (isD0_eq_empty.relabel ![1]).and <|
        IsD0.bdAll 3 <| (isD0_pair_mem.relabel ![8, 0, 13]).not
    have hc1 : IsD0 11 (fun ys : Fin 11 → ZFSet.{u} ↦
        ∃ tag pl, ys 3 = pair tag pl ∧ tag = natZF.{u} 1 ∧
          ∃ i j, pl = pair i j ∧
          ∀ t ∈ ys 1, pair (ys 5) t ∈ ys 10 ↔ ∃ v ∈ ys 6, pair i v ∈ t ∧ pair j v ∈ t) :=
      IsD0.bdEx_eq_pair 3 <|
        ((isD0_eq_natZF 1).relabel ![0]).and <|
        IsD0.bdEx_eq_pair 1 <|
        IsD0.bdAll 5 <|
          (isD0_pair_mem.relabel ![10, 0, 15]).iff <|
            IsD0.bdEx 11 <|
              (isD0_pair_mem.relabel ![2, 0, 1]).and (isD0_pair_mem.relabel ![3, 0, 1])
    have hc2 : IsD0 11 (fun ys : Fin 11 → ZFSet.{u} ↦
        ∃ tag pl, ys 3 = pair tag pl ∧ tag = natZF.{u} 2 ∧
          ∃ i j, pl = pair i j ∧
          ∀ t ∈ ys 1, pair (ys 5) t ∈ ys 10 ↔
            ∃ v₁ ∈ ys 6, ∃ v₂ ∈ ys 6, pair i v₁ ∈ t ∧ pair j v₂ ∈ t ∧ v₁ ∈ v₂) :=
      IsD0.bdEx_eq_pair 3 <|
        ((isD0_eq_natZF 2).relabel ![0]).and <|
        IsD0.bdEx_eq_pair 1 <|
        IsD0.bdAll 5 <|
          (isD0_pair_mem.relabel ![10, 0, 15]).iff <|
            IsD0.bdEx 11 <| IsD0.bdEx 12 <|
              (isD0_pair_mem.relabel ![3, 1, 2]).and <|
              (isD0_pair_mem.relabel ![4, 0, 2]).and (IsD0.of_mem 1 0)
    have hc3 : IsD0 11 (fun ys : Fin 11 → ZFSet.{u} ↦
        ∃ tag i, ys 3 = pair tag i ∧ tag = natZF.{u} 3 ∧
          ∀ t ∈ ys 1, pair (ys 5) t ∈ ys 10 ↔ ∃ v ∈ ys 7, pair i v ∈ t) :=
      IsD0.bdEx_eq_pair 3 <|
        ((isD0_eq_natZF 3).relabel ![0]).and <|
        IsD0.bdAll 3 <|
          (isD0_pair_mem.relabel ![8, 0, 13]).iff <|
            IsD0.bdEx 10 <| isD0_pair_mem.relabel ![3, 0, 1]
    have hc4 : IsD0 11 (fun ys : Fin 11 → ZFSet.{u} ↦
        ∃ tag pl, ys 3 = pair tag pl ∧ tag = natZF.{u} 4 ∧
          ∃ c₁ c₂, pl = pair c₁ c₂ ∧ pair c₁ (ys 4) ∈ ys 9 ∧ pair c₂ (ys 4) ∈ ys 9 ∧
          ∀ t ∈ ys 1, pair (ys 5) t ∈ ys 10 ↔
            (pair (pair c₁ (ys 4)) t ∈ ys 10 → pair (pair c₂ (ys 4)) t ∈ ys 10)) :=
      IsD0.bdEx_eq_pair 3 <|
        ((isD0_eq_natZF 4).relabel ![0]).and <|
        IsD0.bdEx_eq_pair 1 <|
        (isD0_pair_mem.relabel ![0, 8, 13]).and <|
        (isD0_pair_mem.relabel ![1, 8, 13]).and <|
        IsD0.bdAll 5 <|
          (isD0_pair_mem.relabel ![10, 0, 15]).iff <|
            (isD0_pair_pair_mem.relabel ![1, 9, 0, 15]).imp
              (isD0_pair_pair_mem.relabel ![2, 9, 0, 15])
    have hc5 : IsD0 11 (fun ys : Fin 11 → ZFSet.{u} ↦
        ∃ tag pl, ys 3 = pair tag pl ∧ tag = natZF.{u} 5 ∧
          ∃ b c₁, pl = pair b c₁ ∧
          ∃ p2 ∈ ys 8, ∃ k1 Dn1, p2 = pair k1 Dn1 ∧ k1 = insert (ys 4) (ys 4) ∧
            pair c₁ k1 ∈ ys 9 ∧
          ∀ t ∈ ys 1, pair (ys 5) t ∈ ys 10 ↔
            ∀ vb ∈ ys 6, pair b vb ∈ t →
              ∀ y ∈ vb, ∀ t' ∈ Dn1, IsExt t (ys 4) y t' →
                pair (pair c₁ k1) t' ∈ ys 10) :=
      IsD0.bdEx_eq_pair 3 <|
        ((isD0_eq_natZF 5).relabel ![0]).and <|
        IsD0.bdEx_eq_pair 1 <|
        IsD0.bdEx 12 <| IsD0.bdEx_eq_pair 0 <|
        (isD0_eq_insert.relabel ![0, 11, 11]).and <|
        (isD0_pair_mem.relabel ![4, 0, 16]).and <|
        IsD0.bdAll 8 <|
          (isD0_pair_mem.relabel ![13, 0, 18]).iff <|
            IsD0.bdAll 14 <|
              (isD0_pair_mem.relabel ![5, 0, 1]).imp <|
              IsD0.bdAll 0 <|
                IsD0.bdAll 4 <|
                  (isD0_isExt.relabel ![3, 15, 1, 0]).imp
                    (isD0_pair_pair_mem.relabel ![8, 4, 0, 21])
    exact IsD0.bdAll (n := 5) 3 <| IsD0.bdAll_eq_pair 0 <|
      IsD0.bdEx 5 <| IsD0.bdEx_eq_pair 0 <|
        (IsD0.of_eq 0 4).and (hc0.or (hc1.or (hc2.or (hc3.or (hc4.or hc5)))))
  exact hPart1.and hPart2

/-- Soundness of `IsLocalSat`: any witness `(D, F, T)` on transitive `u` with `a = u.sep (· ∈ A)`
agrees with `Delta0A.Eval A` on all subformulas in `F`. -/
theorem isLocalSat_sound {A : Set ZFSet.{u}} {u a D F T : ZFSet.{u}}
    (huTr : u.IsTransitive) (ha : a = u.sep (· ∈ A)) (hsat : IsLocalSat u a D F T) :
    ∀ {n : ℕ} (φ : Delta0A n) {Dn : ZFSet.{u}},
      pair φ.toZFCode (natZF.{u} n) ∈ F →
      pair (natZF.{u} n) Dn ∈ D →
      ∀ (xs : Fin n → ZFSet.{u}), (∀ i, xs i ∈ u) → encodeVec xs ∈ Dn →
        (pair (pair φ.toZFCode (natZF.{u} n)) (encodeVec xs) ∈ T ↔ φ.Eval A xs) := by
  have hD_uniq : ∀ {k Dn₁ Dn₂ : ZFSet.{u}}, pair k Dn₁ ∈ D → pair k Dn₂ ∈ D → Dn₁ = Dn₂ := by
    intro k Dn₁ Dn₂ h1 h2
    exact ((hsat.1 _ h1 _ _ rfl _ h2 _ _ rfl).1 rfl).symm
  intro n φ
  induction φ with
  | @falsum n =>
    intro Dn hF hD xs _ hxsDn
    obtain ⟨_, hpD, _, Dn', hp, rfl, hcases⟩ := hsat.2 _ hF _ _ rfl
    have hEqD : Dn' = Dn := hD_uniq (hp ▸ hpD) hD
    subst hEqD
    rcases hcases with ⟨_, _, heq, rfl, rfl, h0⟩ | ⟨_, _, heq, rfl, _⟩ |
      ⟨_, _, heq, rfl, _⟩ | ⟨_, _, heq, rfl, _⟩ | ⟨_, _, heq, rfl, _⟩ | ⟨_, _, heq, rfl, _⟩
    · exact ⟨fun h ↦ h0 _ hxsDn h, False.elim⟩
    all_goals simp only [Delta0A.toZFCode, pair_inj, natZF_inj] at heq; omega
  | @eq n i j =>
    intro Dn hF hD xs hxsu hxsDn
    obtain ⟨_, hpD, _, Dn', hp, rfl, hcases⟩ := hsat.2 _ hF _ _ rfl
    have hEqD : Dn' = Dn := hD_uniq (hp ▸ hpD) hD
    subst hEqD
    rcases hcases with ⟨_, _, heq, rfl, _⟩ | ⟨_, pl, heq, rfl, i', j', hpl, h1⟩ |
      ⟨_, _, heq, rfl, _⟩ | ⟨_, _, heq, rfl, _⟩ | ⟨_, _, heq, rfl, _⟩ | ⟨_, _, heq, rfl, _⟩
    · simp only [Delta0A.toZFCode, pair_inj, natZF_inj] at heq; omega
    · simp only [Delta0A.toZFCode, pair_inj] at heq
      rw [← heq.2, pair_inj] at hpl
      obtain ⟨rfl, rfl⟩ := hpl
      rw [h1 _ hxsDn, Delta0A.eval_eq]
      constructor
      · rintro ⟨v, _, hi, hj⟩
        rw [pair_natZF_mem_encodeVec] at hi hj
        exact hi.symm.trans hj
      · intro hEq
        exact ⟨xs i, hxsu i, (pair_natZF_mem_encodeVec xs i _).mpr rfl,
          (pair_natZF_mem_encodeVec xs j _).mpr hEq⟩
    all_goals simp only [Delta0A.toZFCode, pair_inj, natZF_inj] at heq; omega
  | @mem n i j =>
    intro Dn hF hD xs hxsu hxsDn
    obtain ⟨_, hpD, _, Dn', hp, rfl, hcases⟩ := hsat.2 _ hF _ _ rfl
    have hEqD : Dn' = Dn := hD_uniq (hp ▸ hpD) hD
    subst hEqD
    rcases hcases with ⟨_, _, heq, rfl, _⟩ | ⟨_, _, heq, rfl, _⟩ |
      ⟨_, pl, heq, rfl, i', j', hpl, h2⟩ | ⟨_, _, heq, rfl, _⟩ | ⟨_, _, heq, rfl, _⟩ |
      ⟨_, _, heq, rfl, _⟩
    · simp only [Delta0A.toZFCode, pair_inj, natZF_inj] at heq; omega
    · simp only [Delta0A.toZFCode, pair_inj, natZF_inj] at heq; omega
    · simp only [Delta0A.toZFCode, pair_inj] at heq
      rw [← heq.2, pair_inj] at hpl
      obtain ⟨rfl, rfl⟩ := hpl
      rw [h2 _ hxsDn, Delta0A.eval_mem]
      constructor
      · rintro ⟨v₁, _, v₂, _, hi, hj, hmem⟩
        rw [pair_natZF_mem_encodeVec] at hi hj
        rwa [← hi, ← hj]
      · intro hmem
        exact ⟨xs i, hxsu i, xs j, hxsu j, (pair_natZF_mem_encodeVec xs i _).mpr rfl,
          (pair_natZF_mem_encodeVec xs j _).mpr rfl, hmem⟩
    all_goals simp only [Delta0A.toZFCode, pair_inj, natZF_inj] at heq; omega
  | @pred n i =>
    intro Dn hF hD xs hxsu hxsDn
    obtain ⟨_, hpD, _, Dn', hp, rfl, hcases⟩ := hsat.2 _ hF _ _ rfl
    have hEqD : Dn' = Dn := hD_uniq (hp ▸ hpD) hD
    subst hEqD
    rcases hcases with ⟨_, _, heq, rfl, _⟩ | ⟨_, _, heq, rfl, _⟩ | ⟨_, _, heq, rfl, _⟩ |
      ⟨_, i', heq, rfl, h3⟩ | ⟨_, _, heq, rfl, _⟩ | ⟨_, _, heq, rfl, _⟩
    · simp only [Delta0A.toZFCode, pair_inj, natZF_inj] at heq; omega
    · simp only [Delta0A.toZFCode, pair_inj, natZF_inj] at heq; omega
    · simp only [Delta0A.toZFCode, pair_inj, natZF_inj] at heq; omega
    · simp only [Delta0A.toZFCode, pair_inj] at heq
      obtain ⟨_, rfl⟩ := heq
      rw [h3 _ hxsDn, Delta0A.eval_pred]
      constructor
      · rintro ⟨v, hva, hi⟩
        rw [pair_natZF_mem_encodeVec] at hi
        subst hi
        rw [ha, mem_sep] at hva
        exact hva.2
      · intro hA
        exact ⟨xs i, ha ▸ mem_sep.mpr ⟨hxsu i, hA⟩, (pair_natZF_mem_encodeVec xs i _).mpr rfl⟩
    all_goals simp only [Delta0A.toZFCode, pair_inj, natZF_inj] at heq; omega
  | @imp n φ₁ φ₂ ih₁ ih₂ =>
    intro Dn hF hD xs hxsu hxsDn
    obtain ⟨_, hpD, _, Dn', hp, rfl, hcases⟩ := hsat.2 _ hF _ _ rfl
    have hEqD : Dn' = Dn := hD_uniq (hp ▸ hpD) hD
    subst hEqD
    rcases hcases with ⟨_, _, heq, rfl, _⟩ | ⟨_, _, heq, rfl, _⟩ | ⟨_, _, heq, rfl, _⟩ |
      ⟨_, _, heq, rfl, _⟩ | ⟨_, pl, heq, rfl, c₁, c₂, hpl, hF₁, hF₂, h4⟩ | ⟨_, _, heq, rfl, _⟩
    · simp only [Delta0A.toZFCode, pair_inj, natZF_inj] at heq; omega
    · simp only [Delta0A.toZFCode, pair_inj, natZF_inj] at heq; omega
    · simp only [Delta0A.toZFCode, pair_inj, natZF_inj] at heq; omega
    · simp only [Delta0A.toZFCode, pair_inj, natZF_inj] at heq; omega
    · simp only [Delta0A.toZFCode, pair_inj] at heq
      rw [← heq.2, pair_inj] at hpl
      obtain ⟨rfl, rfl⟩ := hpl
      rw [h4 _ hxsDn, Delta0A.eval_imp, ih₁ hF₁ hD xs hxsu hxsDn, ih₂ hF₂ hD xs hxsu hxsDn]
    · simp only [Delta0A.toZFCode, pair_inj, natZF_inj] at heq; omega
  | @bdAll n b ψ ih =>
    intro Dn hF hD xs hxsu hxsDn
    obtain ⟨_, hpD, _, Dn', hp, rfl, hcases⟩ := hsat.2 _ hF _ _ rfl
    have hEqD : Dn' = Dn := hD_uniq (hp ▸ hpD) hD
    subst hEqD
    rcases hcases with ⟨_, _, heq, rfl, _⟩ | ⟨_, _, heq, rfl, _⟩ | ⟨_, _, heq, rfl, _⟩ |
      ⟨_, _, heq, rfl, _⟩ | ⟨_, _, heq, rfl, _⟩ |
      ⟨_, pl, heq, rfl, b', c₁, hpl, p2, hp2D, k1, Dn1, hp2, hk1, hF₁, h5⟩
    · simp only [Delta0A.toZFCode, pair_inj, natZF_inj] at heq; omega
    · simp only [Delta0A.toZFCode, pair_inj, natZF_inj] at heq; omega
    · simp only [Delta0A.toZFCode, pair_inj, natZF_inj] at heq; omega
    · simp only [Delta0A.toZFCode, pair_inj, natZF_inj] at heq; omega
    · simp only [Delta0A.toZFCode, pair_inj, natZF_inj] at heq; omega
    · simp only [Delta0A.toZFCode, pair_inj] at heq
      rw [← heq.2, pair_inj] at hpl
      obtain ⟨rfl, rfl⟩ := hpl
      have hk1Eq : k1 = natZF.{u} (n + 1) := by
        rw [hk1, natZF_succ]
      have hDn1D : pair (natZF.{u} (n + 1)) Dn1 ∈ D := hk1Eq ▸ (hp2 ▸ hp2D)
      have hF₁' : pair ψ.toZFCode (natZF.{u} (n + 1)) ∈ F := hk1Eq ▸ hF₁
      rw [h5 _ hxsDn, Delta0A.eval_bdAll]
      constructor
      · intro hAll y hyb
        have hyu : y ∈ u := huTr.mem_trans hyb (hxsu b)
        obtain ⟨t', ht'Dn1, hext⟩ :=
          (hsat.1 _ hD _ _ rfl _ (hp2 ▸ hp2D) _ _ rfl).2 hk1 _ hxsDn y hyu
        have ht'Eq : t' = encodeVec (Fin.snoc xs y) :=
          (isExt_iff.mp hext).trans (encodeVec_snoc xs y).symm
        have hsnocu : ∀ i, Fin.snoc (α := fun _ ↦ ZFSet.{u}) xs y i ∈ u := fun i ↦ by
          cases i using Fin.lastCases with
          | last => simpa using hyu
          | cast j => simpa using hxsu j
        have hT := hAll (xs b) (hxsu b) ((pair_natZF_mem_encodeVec xs b _).mpr rfl) y hyb
          t' ht'Dn1 hext
        rw [hk1Eq, ht'Eq] at hT
        exact (ih hF₁' hDn1D (Fin.snoc xs y) hsnocu (ht'Eq ▸ ht'Dn1)).mp hT
      · intro hAll vb _ hvb y hyb t' ht'Dn1 hext
        rw [pair_natZF_mem_encodeVec] at hvb
        subst hvb
        have hyu : y ∈ u := huTr.mem_trans hyb (hxsu b)
        have ht'Eq : t' = encodeVec (Fin.snoc xs y) :=
          (isExt_iff.mp hext).trans (encodeVec_snoc xs y).symm
        have hsnocu : ∀ i, Fin.snoc (α := fun _ ↦ ZFSet.{u}) xs y i ∈ u := fun i ↦ by
          cases i using Fin.lastCases with
          | last => simpa using hyu
          | cast j => simpa using hxsu j
        rw [hk1Eq, ht'Eq]
        exact (ih hF₁' hDn1D (Fin.snoc xs y) hsnocu (ht'Eq ▸ ht'Dn1)).mpr (hAll y hyb)

/-- Maximum arity reached inside a `Delta0A n` formula. -/
def Delta0A.maxArity : {n : ℕ} → Delta0A n → ℕ
  | n, .falsum => n
  | n, .eq _ _ => n
  | n, .mem _ _ => n
  | n, .pred _ => n
  | _, .imp φ₁ φ₂ => max φ₁.maxArity φ₂.maxArity
  | _, .bdAll _ ψ => ψ.maxArity

theorem Delta0A.le_maxArity : ∀ {n : ℕ} (φ : Delta0A n), n ≤ φ.maxArity
  | _, .falsum => le_rfl
  | _, .eq _ _ => le_rfl
  | _, .mem _ _ => le_rfl
  | _, .pred _ => le_rfl
  | _, .imp φ₁ _ => le_trans φ₁.le_maxArity (le_max_left _ _)
  | _, .bdAll _ ψ => le_trans (Nat.le_succ _) ψ.le_maxArity

/-- Finite set of `(code, arity)` pairs for all subformulas of `φ`. -/
noncomputable def Delta0A.subformSet : {n : ℕ} → Delta0A n → ZFSet.{u}
  | n, .falsum => {pair (Delta0A.falsum (n := n)).toZFCode (natZF.{u} n)}
  | n, .eq i j => {pair (Delta0A.eq (n := n) i j).toZFCode (natZF.{u} n)}
  | n, .mem i j => {pair (Delta0A.mem (n := n) i j).toZFCode (natZF.{u} n)}
  | n, .pred i => {pair (Delta0A.pred (n := n) i).toZFCode (natZF.{u} n)}
  | n, .imp φ₁ φ₂ =>
    insert (pair (Delta0A.imp φ₁ φ₂).toZFCode (natZF.{u} n)) (φ₁.subformSet ∪ φ₂.subformSet)
  | n, .bdAll b ψ =>
    insert (pair (Delta0A.bdAll b ψ).toZFCode (natZF.{u} n)) ψ.subformSet

@[simp] theorem Delta0A.subformSet_falsum (n : ℕ) :
    (Delta0A.falsum (n := n)).subformSet.{u} =
      {pair (Delta0A.falsum (n := n)).toZFCode (natZF.{u} n)} := rfl

@[simp] theorem Delta0A.subformSet_eq {n : ℕ} (i j : Fin n) :
    (Delta0A.eq i j).subformSet.{u} = {pair (Delta0A.eq i j).toZFCode (natZF.{u} n)} := rfl

@[simp] theorem Delta0A.subformSet_mem {n : ℕ} (i j : Fin n) :
    (Delta0A.mem i j).subformSet.{u} = {pair (Delta0A.mem i j).toZFCode (natZF.{u} n)} := rfl

@[simp] theorem Delta0A.subformSet_pred {n : ℕ} (i : Fin n) :
    (Delta0A.pred i).subformSet.{u} = {pair (Delta0A.pred i).toZFCode (natZF.{u} n)} := rfl

@[simp] theorem Delta0A.subformSet_imp {n : ℕ} (φ₁ φ₂ : Delta0A n) :
    (Delta0A.imp φ₁ φ₂).subformSet.{u} =
      insert (pair (Delta0A.imp φ₁ φ₂).toZFCode (natZF.{u} n))
        (φ₁.subformSet ∪ φ₂.subformSet) := rfl

@[simp] theorem Delta0A.subformSet_bdAll {n : ℕ} (b : Fin n) (ψ : Delta0A (n + 1)) :
    (Delta0A.bdAll b ψ).subformSet.{u} =
      insert (pair (Delta0A.bdAll b ψ).toZFCode (natZF.{u} n)) ψ.subformSet := rfl

theorem Delta0A.self_mem_subformSet :
    ∀ {n : ℕ} (φ : Delta0A n), pair φ.toZFCode.{u} (natZF.{u} n) ∈ φ.subformSet.{u}
  | _, .falsum => mem_singleton.mpr rfl
  | _, .eq _ _ => mem_singleton.mpr rfl
  | _, .mem _ _ => mem_singleton.mpr rfl
  | _, .pred _ => mem_singleton.mpr rfl
  | _, .imp _ _ => mem_insert_iff.mpr (Or.inl rfl)
  | _, .bdAll _ _ => mem_insert_iff.mpr (Or.inl rfl)

theorem Delta0A.subformSet_mem_jensen {ρ : Ordinal.{u}} (hρ : 0 < ρ) :
    ∀ {n : ℕ} (φ : Delta0A n), φ.subformSet.{u} ∈ jensen ρ := by
  have hrc := isRudClosedSet_jensen_of_pos hρ
  intro n φ
  induction φ with
  | falsum =>
    exact hrc.singleton_mem
      (hrc.pair_mem (Delta0A.toZFCode_mem_jensen hρ _) (natZF_mem_jensen hρ _))
  | eq i j =>
    exact hrc.singleton_mem
      (hrc.pair_mem (Delta0A.toZFCode_mem_jensen hρ _) (natZF_mem_jensen hρ _))
  | mem i j =>
    exact hrc.singleton_mem
      (hrc.pair_mem (Delta0A.toZFCode_mem_jensen hρ _) (natZF_mem_jensen hρ _))
  | pred i =>
    exact hrc.singleton_mem
      (hrc.pair_mem (Delta0A.toZFCode_mem_jensen hρ _) (natZF_mem_jensen hρ _))
  | imp φ₁ φ₂ ih₁ ih₂ =>
    exact hrc.insert_mem
      (hrc.pair_mem (Delta0A.toZFCode_mem_jensen hρ _) (natZF_mem_jensen hρ _))
      (hrc.union_mem ih₁ ih₂)
  | bdAll b ψ ih =>
    exact hrc.insert_mem
      (hrc.pair_mem (Delta0A.toZFCode_mem_jensen hρ _) (natZF_mem_jensen hρ _)) ih

/-- Finite domain table `D_M(u) = { pair (natZF k) (finSeqsOfLen k u) | k ≤ M }`. -/
noncomputable def domTable (u : ZFSet.{u}) : ℕ → ZFSet.{u}
  | 0 => {pair (natZF.{u} 0) (finSeqsOfLen 0 u)}
  | m + 1 => insert (pair (natZF.{u} (m + 1)) (finSeqsOfLen (m + 1) u)) (domTable u m)

theorem mem_domTable_iff {u : ZFSet.{u}} :
    ∀ (m : ℕ) (p : ZFSet.{u}), p ∈ domTable u m ↔
      ∃ k ≤ m, p = pair (natZF.{u} k) (finSeqsOfLen k u) := by
  intro m
  induction m with
  | zero =>
    intro p
    simp only [domTable, mem_singleton, Nat.le_zero, exists_eq_left]
  | succ m ih =>
    intro p
    simp only [domTable, mem_insert_iff, ih]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨m + 1, le_rfl, rfl⟩
      · exact ⟨k, Nat.le_succ_of_le hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨k, Nat.lt_succ_iff.mp hlt, rfl⟩

theorem domTable_mem_jensen {ρ : Ordinal.{u}} (hρ : 0 < ρ) {u : ZFSet.{u}}
    (hu : u ∈ jensen ρ) : ∀ m : ℕ, domTable u m ∈ jensen ρ := by
  have hrc := isRudClosedSet_jensen_of_pos hρ
  intro m
  induction m with
  | zero =>
    exact hrc.singleton_mem
      (hrc.pair_mem (natZF_mem_jensen hρ 0) (finSeqsOfLen_mem_jensen hρ hu 0))
  | succ m ih =>
    exact hrc.insert_mem
      (hrc.pair_mem (natZF_mem_jensen hρ (m + 1)) (finSeqsOfLen_mem_jensen hρ hu (m + 1))) ih

/-- Exact local satisfaction set `T` for a single formula `φ : Delta0A n` over `⟨u, A⟩`. -/
noncomputable def Delta0A.localSatTable (A : Set ZFSet.{u}) (u : ZFSet.{u}) :
    {n : ℕ} → Delta0A n → ZFSet.{u}
  | n, φ =>
    let self := ({pair φ.toZFCode.{u} (natZF.{u} n)} : ZFSet.{u}).prod
      ((finSeqsOfLen n u).sep (fun s ↦ ∃ xs : Fin n → ZFSet.{u}, s = encodeVec xs ∧ φ.Eval A xs))
    match φ with
    | .imp φ₁ φ₂ => self ∪ φ₁.localSatTable A u ∪ φ₂.localSatTable A u
    | .bdAll _ ψ => self ∪ ψ.localSatTable A u
    | _ => self

private lemma mem_subformSet_of_mem_localSatTable {A : Set ZFSet.{u}} {u : ZFSet.{u}}
    {k : ℕ} (ψ : Delta0A k) {t : ZFSet.{u}} :
    ∀ {n : ℕ} (φ : Delta0A n),
      pair (pair ψ.toZFCode.{u} (natZF.{u} k)) t ∈ φ.localSatTable A u →
      pair ψ.toZFCode.{u} (natZF.{u} k) ∈ φ.subformSet.{u} := by
  intro n φ hT
  induction φ with
  | falsum | eq _ _ | mem _ _ | pred _ =>
    simp only [Delta0A.localSatTable, mem_prod, mem_singleton, pair_inj] at hT
    obtain ⟨_, rfl, _, _, h1, _⟩ := hT
    exact mem_singleton.mpr h1
  | imp a b iha ihb =>
    simp only [Delta0A.localSatTable, mem_union, mem_prod, mem_singleton, pair_inj] at hT
    simp only [Delta0A.subformSet, mem_insert_iff, mem_union]
    rcases hT with (⟨_, rfl, _, _, h1, _⟩ | h1) | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl (iha h1))
    · exact Or.inr (Or.inr (ihb h2))
  | bdAll b a iha =>
    simp only [Delta0A.localSatTable, mem_union, mem_prod, mem_singleton, pair_inj] at hT
    simp only [Delta0A.subformSet, mem_insert_iff]
    rcases hT with ⟨_, rfl, _, _, h1, _⟩ | h1
    · exact Or.inl h1
    · exact Or.inr (iha h1)

private lemma pair_mem_localSatTable_iff {A : Set ZFSet.{u}} {u : ZFSet.{u}} :
    ∀ {n : ℕ} (φ : Delta0A n) {m : ℕ} (ψ : Delta0A m) (t : ZFSet.{u}),
      pair ψ.toZFCode.{u} (natZF.{u} m) ∈ φ.subformSet.{u} →
      (pair (pair ψ.toZFCode.{u} (natZF.{u} m)) t ∈ φ.localSatTable A u ↔
        t ∈ finSeqsOfLen m u ∧ ∃ xs : Fin m → ZFSet.{u}, t = encodeVec xs ∧ ψ.Eval A xs) := by
  intro n φ
  induction φ with
  | falsum | eq _ _ | mem _ _ | pred _ =>
    intro m ψ t hmem
    simp only [Delta0A.subformSet, mem_singleton, pair_inj, natZF_inj] at hmem
    obtain ⟨hcode, rfl⟩ := hmem
    have hψ : ψ = _ := Delta0A.toZFCode_injective hcode
    subst hψ
    simp only [Delta0A.localSatTable, mem_prod, mem_singleton, mem_sep, pair_inj]
    exact ⟨fun ⟨_, rfl, _, h, _, rfl⟩ ↦ h, fun h ↦ ⟨_, rfl, t, h, rfl, rfl⟩⟩
  | imp φ₁ φ₂ ih₁ ih₂ =>
    intro m ψ t hmem
    simp only [Delta0A.subformSet, mem_insert_iff, mem_union] at hmem
    simp only [Delta0A.localSatTable, mem_union, mem_prod, mem_singleton, mem_sep, pair_inj]
    constructor
    · rintro ((⟨_, rfl, _, hsep, h1, rfl⟩ | hT₁) | hT₂)
      · rw [pair_inj, natZF_inj] at h1
        obtain ⟨hcode, rfl⟩ := h1
        have hψ : ψ = Delta0A.imp φ₁ φ₂ := Delta0A.toZFCode_injective hcode
        subst hψ
        exact hsep
      · exact (ih₁ ψ t (mem_subformSet_of_mem_localSatTable ψ φ₁ hT₁)).mp hT₁
      · exact (ih₂ ψ t (mem_subformSet_of_mem_localSatTable ψ φ₂ hT₂)).mp hT₂
    · intro h
      rcases hmem with hSelf | (h1 | h2)
      · rw [pair_inj, natZF_inj] at hSelf
        obtain ⟨hcode, rfl⟩ := hSelf
        have hψ : ψ = Delta0A.imp φ₁ φ₂ := Delta0A.toZFCode_injective hcode
        subst hψ
        exact Or.inl (Or.inl ⟨_, rfl, t, h, rfl, rfl⟩)
      · exact Or.inl (Or.inr ((ih₁ ψ t h1).mpr h))
      · exact Or.inr ((ih₂ ψ t h2).mpr h)
  | bdAll b φ₁ ih₁ =>
    intro m ψ t hmem
    simp only [Delta0A.subformSet, mem_insert_iff] at hmem
    simp only [Delta0A.localSatTable, mem_union, mem_prod, mem_singleton, mem_sep, pair_inj]
    constructor
    · rintro (⟨_, rfl, _, hsep, h1, rfl⟩ | hT₁)
      · rw [pair_inj, natZF_inj] at h1
        obtain ⟨hcode, rfl⟩ := h1
        have hψ : ψ = Delta0A.bdAll b φ₁ := Delta0A.toZFCode_injective hcode
        subst hψ
        exact hsep
      · exact (ih₁ ψ t (mem_subformSet_of_mem_localSatTable ψ φ₁ hT₁)).mp hT₁
    · intro h
      rcases hmem with hSelf | h1
      · rw [pair_inj, natZF_inj] at hSelf
        obtain ⟨hcode, rfl⟩ := hSelf
        have hψ : ψ = Delta0A.bdAll b φ₁ := Delta0A.toZFCode_injective hcode
        subst hψ
        exact Or.inl ⟨_, rfl, t, h, rfl, rfl⟩
      · exact Or.inr ((ih₁ ψ t h1).mpr h)

/-- Completeness of `IsLocalSat`: for every amenable `⟨jensen ρ, A⟩`, transitive `u ∈ jensen ρ`,
and `φ : Delta0A n`, the witness `(domTable u φ.maxArity, φ.subformSet, φ.localSatTable A u)`
belongs to `jensen ρ` and satisfies `IsLocalSat`. -/
theorem exists_isLocalSat {ρ : Ordinal.{u}} {A : Set ZFSet.{u}}
    (hρ : 0 < ρ) (hA : IsAmenable ρ A) {u : ZFSet.{u}} (hu : u ∈ jensen ρ)
    (huTr : u.IsTransitive) {n : ℕ} (φ : Delta0A n) :
    ∃ D ∈ jensen ρ, ∃ F ∈ jensen ρ, ∃ T ∈ jensen ρ,
      F = φ.subformSet.{u} ∧
      IsLocalSat u (u.sep (· ∈ A)) D F T ∧
      pair φ.toZFCode.{u} (natZF.{u} n) ∈ F ∧
      pair (natZF.{u} n) (finSeqsOfLen n u) ∈ D ∧
      ∀ (xs : Fin n → ZFSet.{u}), (∀ i, xs i ∈ u) →
        (pair (pair φ.toZFCode.{u} (natZF.{u} n)) (encodeVec xs) ∈ T ↔ φ.Eval A xs) := by
  have hrc := isRudClosedSet_jensen_of_pos hρ
  have haJ : u.sep (· ∈ A) ∈ jensen ρ := hA.2 u hu
  let M := φ.maxArity
  let D := domTable u M
  let F := φ.subformSet.{u}
  let T := φ.localSatTable A u
  have hDJ : D ∈ jensen ρ := domTable_mem_jensen hρ hu M
  have hFJ : F ∈ jensen ρ := φ.subformSet_mem_jensen hρ
  have hD_sat : ∀ p₁ ∈ D, ∀ k Dn, p₁ = pair k Dn →
      ∀ p₂ ∈ D, ∀ k1 Dn1, p₂ = pair k1 Dn1 →
        (k1 = k → Dn1 = Dn) ∧
        (k1 = insert k k → ∀ t ∈ Dn, ∀ y ∈ u, ∃ t' ∈ Dn1, IsExt t k y t') := by
    intro p₁ hp₁ k Dn h1 p₂ hp₂ k1 Dn1 h2
    obtain ⟨m₁, _, hpm₁⟩ := (mem_domTable_iff M p₁).mp hp₁
    obtain ⟨m₂, _, hpm₂⟩ := (mem_domTable_iff M p₂).mp hp₂
    rw [h1, pair_inj] at hpm₁
    rw [h2, pair_inj] at hpm₂
    obtain ⟨rfl, rfl⟩ := hpm₁
    obtain ⟨rfl, rfl⟩ := hpm₂
    constructor
    · intro hk
      have hm : m₂ = m₁ := natZF_inj.mp hk
      subst hm; rfl
    · intro hk t ht y hy
      have hm : m₂ = m₁ + 1 := by
        apply natZF_inj.mp
        rw [hk, natZF_succ]
      subst hm
      obtain ⟨xs, hxs, rfl⟩ := (mem_finSeqsOfLen_iff m₁ t).mp ht
      refine ⟨encodeVec (Fin.snoc xs y), (mem_finSeqsOfLen_iff (m₁ + 1) _).mpr ⟨Fin.snoc xs y,
        fun i ↦ by
          cases i using Fin.lastCases with
          | last => simpa using hy
          | cast j => simpa using hxs j,
        rfl⟩, isExt_iff.mpr (encodeVec_snoc xs y)⟩
  have hSubInfo : ∀ {m : ℕ} (ψ : Delta0A m), ψ.maxArity ≤ M →
      ∀ ck ∈ ψ.subformSet.{u}, ∃ (k : ℕ) (θ : Delta0A k),
        k ≤ M ∧ θ.maxArity ≤ M ∧ ck = pair θ.toZFCode.{u} (natZF.{u} k) ∧
        (∀ ck' ∈ θ.subformSet.{u}, ck' ∈ ψ.subformSet.{u}) := by
    intro m ψ
    induction ψ with
    | falsum | eq _ _ | mem _ _ | pred _ =>
      intro hle ck hck
      rw [Delta0A.subformSet, mem_singleton] at hck
      exact ⟨_, _, le_trans (Delta0A.le_maxArity _) hle, hle, hck, fun _ h ↦ h⟩
    | imp ψ₁ ψ₂ ih₁ ih₂ =>
      intro hle ck hck
      simp only [Delta0A.subformSet, mem_insert_iff, mem_union] at hck
      rcases hck with rfl | h1 | h2
      · exact ⟨_, _, le_trans (Delta0A.le_maxArity _) hle, hle, rfl, fun _ h ↦ h⟩
      · obtain ⟨k, θ, hk, hθm, hck, hsub⟩ := ih₁ (le_trans (le_max_left _ _) hle) ck h1
        exact ⟨k, θ, hk, hθm, hck, fun z hz ↦
          mem_insert_of_mem _ (mem_union.mpr (Or.inl (hsub z hz)))⟩
      · obtain ⟨k, θ, hk, hθm, hck, hsub⟩ := ih₂ (le_trans (le_max_right _ _) hle) ck h2
        exact ⟨k, θ, hk, hθm, hck, fun z hz ↦
          mem_insert_of_mem _ (mem_union.mpr (Or.inr (hsub z hz)))⟩
    | bdAll b ψ₁ ih₁ =>
      intro hle ck hck
      simp only [Delta0A.subformSet, mem_insert_iff] at hck
      rcases hck with rfl | h1
      · exact ⟨_, _, le_trans (Delta0A.le_maxArity _) hle, hle, rfl, fun _ h ↦ h⟩
      · obtain ⟨k, θ, hk, hθm, hck, hsub⟩ := ih₁ hle ck h1
        exact ⟨k, θ, hk, hθm, hck, fun z hz ↦ mem_insert_of_mem _ (hsub z hz)⟩
  have hTJ : ∀ {m : ℕ} (ψ : Delta0A m), ψ.localSatTable A u ∈ jensen ρ := by
    intro m ψ
    induction ψ with
    | @falsum m =>
      have hSep : (finSeqsOfLen m u).sep (fun s ↦
          ∃ xs : Fin m → ZFSet.{u}, s = encodeVec xs ∧ (Delta0A.falsum (n := m)).Eval A xs) =
          ∅ := by
        ext s; simp
      change ({pair (Delta0A.falsum (n := m)).toZFCode (natZF m)} : ZFSet.{u}).prod _ ∈ jensen ρ
      rw [hSep]
      exact hrc.prod_mem (hrc.singleton_mem (hrc.pair_mem (Delta0A.toZFCode_mem_jensen hρ _)
        (natZF_mem_jensen hρ m))) hrc.empty_mem
    | @eq m i j =>
      have hSepEq : (finSeqsOfLen m u).sep
          (fun s ↦ ∃ xs : Fin m → ZFSet.{u}, s = encodeVec xs ∧ (Delta0A.eq i j).Eval A xs) =
          (finSeqsOfLen m u).sep
            (fun t ↦ ∃ v ∈ u, pair (natZF i.val) v ∈ t ∧ pair (natZF j.val) v ∈ t) := by
        ext t; simp only [mem_sep]
        refine and_congr_right fun ht ↦ ?_
        obtain ⟨xs, hxsu, rfl⟩ := (mem_finSeqsOfLen_iff m t).mp ht
        constructor
        · rintro ⟨ys, hys, hEq⟩
          have hxy : ys = xs := funext fun r ↦
            (pair_natZF_mem_encodeVec xs r (ys r)).mp
              (hys ▸ (pair_natZF_mem_encodeVec ys r _).mpr rfl)
          rw [hxy] at hEq
          exact ⟨xs i, hxsu i, (pair_natZF_mem_encodeVec xs i _).mpr rfl,
            (pair_natZF_mem_encodeVec xs j _).mpr hEq⟩
        · rintro ⟨v, _, hi, hj⟩
          rw [pair_natZF_mem_encodeVec] at hi hj
          exact ⟨xs, rfl, hi.symm.trans hj⟩
      change ({pair (Delta0A.eq i j).toZFCode (natZF m)} : ZFSet.{u}).prod _ ∈ jensen ρ
      rw [hSepEq]
      have hD0 : IsD0 4 (fun zs : Fin 4 → ZFSet.{u} ↦
          ∃ v ∈ zs 1, pair (zs 2) v ∈ zs 0 ∧ pair (zs 3) v ∈ zs 0) :=
        IsD0.bdEx 1 <| (isD0_pair_mem.relabel ![3, 0, 1]).and (isD0_pair_mem.relabel ![4, 0, 1])
      have hSepJ : (finSeqsOfLen m u).sep
          (fun t ↦ ∃ v ∈ u, pair (natZF i.val) v ∈ t ∧ pair (natZF j.val) v ∈ t) ∈ jensen ρ :=
        hrc hD0.isRudimentary_sep ![finSeqsOfLen m u, u, natZF i.val, natZF j.val]
          (fun k ↦ by match k with
            | 0 => exact finSeqsOfLen_mem_jensen hρ hu m
            | 1 => exact hu
            | 2 => exact natZF_mem_jensen hρ i.val
            | 3 => exact natZF_mem_jensen hρ j.val)
      exact hrc.prod_mem (hrc.singleton_mem (hrc.pair_mem (Delta0A.toZFCode_mem_jensen hρ _)
        (natZF_mem_jensen hρ m))) hSepJ
    | @mem m i j =>
      have hSepEq : (finSeqsOfLen m u).sep
          (fun s ↦ ∃ xs : Fin m → ZFSet.{u}, s = encodeVec xs ∧ (Delta0A.mem i j).Eval A xs) =
          (finSeqsOfLen m u).sep (fun t ↦ ∃ v₁ ∈ u, ∃ v₂ ∈ u,
            pair (natZF i.val) v₁ ∈ t ∧ pair (natZF j.val) v₂ ∈ t ∧ v₁ ∈ v₂) := by
        ext t; simp only [mem_sep]
        refine and_congr_right fun ht ↦ ?_
        obtain ⟨xs, hxsu, rfl⟩ := (mem_finSeqsOfLen_iff m t).mp ht
        constructor
        · rintro ⟨ys, hys, hmem⟩
          have hxy : ys = xs := funext fun r ↦
            (pair_natZF_mem_encodeVec xs r (ys r)).mp
              (hys ▸ (pair_natZF_mem_encodeVec ys r _).mpr rfl)
          rw [hxy] at hmem
          exact ⟨xs i, hxsu i, xs j, hxsu j, (pair_natZF_mem_encodeVec xs i _).mpr rfl,
            (pair_natZF_mem_encodeVec xs j _).mpr rfl, hmem⟩
        · rintro ⟨v₁, _, v₂, _, hi, hj, hmem⟩
          rw [pair_natZF_mem_encodeVec] at hi hj
          exact ⟨xs, rfl, by change xs i ∈ xs j; rwa [← hi, ← hj]⟩
      change ({pair (Delta0A.mem i j).toZFCode (natZF m)} : ZFSet.{u}).prod _ ∈ jensen ρ
      rw [hSepEq]
      have hD0 : IsD0 4 (fun zs : Fin 4 → ZFSet.{u} ↦
          ∃ v₁ ∈ zs 1, ∃ v₂ ∈ zs 1, pair (zs 2) v₁ ∈ zs 0 ∧ pair (zs 3) v₂ ∈ zs 0 ∧ v₁ ∈ v₂) :=
        IsD0.bdEx 1 <| IsD0.bdEx 2 <|
          (isD0_pair_mem.relabel ![4, 1, 2]).and <|
          (isD0_pair_mem.relabel ![5, 0, 2]).and (IsD0.of_mem 1 0)
      have hSepJ : (finSeqsOfLen m u).sep (fun t ↦ ∃ v₁ ∈ u, ∃ v₂ ∈ u,
          pair (natZF i.val) v₁ ∈ t ∧ pair (natZF j.val) v₂ ∈ t ∧ v₁ ∈ v₂) ∈ jensen ρ :=
        hrc hD0.isRudimentary_sep ![finSeqsOfLen m u, u, natZF i.val, natZF j.val]
          (fun k ↦ by match k with
            | 0 => exact finSeqsOfLen_mem_jensen hρ hu m
            | 1 => exact hu
            | 2 => exact natZF_mem_jensen hρ i.val
            | 3 => exact natZF_mem_jensen hρ j.val)
      exact hrc.prod_mem (hrc.singleton_mem (hrc.pair_mem (Delta0A.toZFCode_mem_jensen hρ _)
        (natZF_mem_jensen hρ m))) hSepJ
    | @pred m i =>
      have hSepEq : (finSeqsOfLen m u).sep
          (fun s ↦ ∃ xs : Fin m → ZFSet.{u}, s = encodeVec xs ∧ (Delta0A.pred i).Eval A xs) =
          (finSeqsOfLen m u).sep (fun t ↦ ∃ v ∈ u.sep (· ∈ A), pair (natZF i.val) v ∈ t) := by
        ext t; simp only [mem_sep]
        refine and_congr_right fun ht ↦ ?_
        obtain ⟨xs, hxsu, rfl⟩ := (mem_finSeqsOfLen_iff m t).mp ht
        constructor
        · rintro ⟨ys, hys, hA'⟩
          have hxy : ys = xs := funext fun r ↦
            (pair_natZF_mem_encodeVec xs r (ys r)).mp
              (hys ▸ (pair_natZF_mem_encodeVec ys r _).mpr rfl)
          rw [hxy] at hA'
          exact ⟨xs i, ⟨hxsu i, hA'⟩, (pair_natZF_mem_encodeVec xs i _).mpr rfl⟩
        · rintro ⟨v, hva, hi⟩
          rw [pair_natZF_mem_encodeVec] at hi
          exact ⟨xs, rfl, by change xs i ∈ A; rw [← hi]; exact hva.2⟩
      change ({pair (Delta0A.pred i).toZFCode (natZF m)} : ZFSet.{u}).prod _ ∈ jensen ρ
      rw [hSepEq]
      have hD0 : IsD0 3 (fun zs : Fin 3 → ZFSet.{u} ↦ ∃ v ∈ zs 1, pair (zs 2) v ∈ zs 0) :=
        IsD0.bdEx 1 <| isD0_pair_mem.relabel ![3, 0, 1]
      have hSepJ : (finSeqsOfLen m u).sep
          (fun t ↦ ∃ v ∈ u.sep (· ∈ A), pair (natZF i.val) v ∈ t) ∈ jensen ρ :=
        hrc hD0.isRudimentary_sep ![finSeqsOfLen m u, u.sep (· ∈ A), natZF i.val]
          (fun k ↦ by match k with
            | 0 => exact finSeqsOfLen_mem_jensen hρ hu m
            | 1 => exact haJ
            | 2 => exact natZF_mem_jensen hρ i.val)
      exact hrc.prod_mem (hrc.singleton_mem (hrc.pair_mem (Delta0A.toZFCode_mem_jensen hρ _)
        (natZF_mem_jensen hρ m))) hSepJ
    | @imp m ψ₁ ψ₂ ih₁ ih₂ =>
      have hSepEq : (finSeqsOfLen m u).sep
          (fun s ↦ ∃ xs : Fin m → ZFSet.{u}, s = encodeVec xs ∧ (Delta0A.imp ψ₁ ψ₂).Eval A xs) =
          (finSeqsOfLen m u).sep (fun t ↦
            pair (pair ψ₁.toZFCode (natZF m)) t ∈ ψ₁.localSatTable A u →
            pair (pair ψ₂.toZFCode (natZF m)) t ∈ ψ₂.localSatTable A u) := by
        ext t; simp only [mem_sep]
        refine and_congr_right fun ht ↦ ?_
        obtain ⟨xs, _, rfl⟩ := (mem_finSeqsOfLen_iff m t).mp ht
        rw [pair_mem_localSatTable_iff ψ₁ ψ₁ _ ψ₁.self_mem_subformSet,
          pair_mem_localSatTable_iff ψ₂ ψ₂ _ ψ₂.self_mem_subformSet]
        have hEq1 : (∃ ys : Fin m → ZFSet.{u}, encodeVec xs = encodeVec ys ∧ ψ₁.Eval A ys) ↔
            ψ₁.Eval A xs := by
          constructor
          · rintro ⟨ys, hys, h⟩
            have hxy : ys = xs := funext fun r ↦
              (pair_natZF_mem_encodeVec xs r (ys r)).mp
                (hys ▸ (pair_natZF_mem_encodeVec ys r _).mpr rfl)
            exact hxy ▸ h
          · exact fun h ↦ ⟨xs, rfl, h⟩
        have hEq2 : (∃ ys : Fin m → ZFSet.{u}, encodeVec xs = encodeVec ys ∧ ψ₂.Eval A ys) ↔
            ψ₂.Eval A xs := by
          constructor
          · rintro ⟨ys, hys, h⟩
            have hxy : ys = xs := funext fun r ↦
              (pair_natZF_mem_encodeVec xs r (ys r)).mp
                (hys ▸ (pair_natZF_mem_encodeVec ys r _).mpr rfl)
            exact hxy ▸ h
          · exact fun h ↦ ⟨xs, rfl, h⟩
        have hEq3 : (∃ ys : Fin m → ZFSet.{u}, encodeVec xs = encodeVec ys ∧
              (Delta0A.imp ψ₁ ψ₂).Eval A ys) ↔ (ψ₁.Eval A xs → ψ₂.Eval A xs) := by
          constructor
          · rintro ⟨ys, hys, h⟩
            have hxy : ys = xs := funext fun r ↦
              (pair_natZF_mem_encodeVec xs r (ys r)).mp
                (hys ▸ (pair_natZF_mem_encodeVec ys r _).mpr rfl)
            exact hxy ▸ h
          · exact fun h ↦ ⟨xs, rfl, h⟩
        rw [hEq3]
        exact ⟨fun h h1 ↦ ⟨ht, hEq2.mpr (h (hEq1.mp h1.2))⟩,
          fun h h1 ↦ hEq2.mp (h ⟨ht, hEq1.mpr h1⟩).2⟩
      have hD0 : IsD0 5 (fun zs : Fin 5 → ZFSet.{u} ↦
          pair (zs 1) (zs 0) ∈ zs 2 → pair (zs 3) (zs 0) ∈ zs 4) :=
        (isD0_pair_mem.relabel ![1, 0, 2]).imp (isD0_pair_mem.relabel ![3, 0, 4])
      let p₁ := pair ψ₁.toZFCode.{u} (natZF.{u} m)
      let p₂ := pair ψ₂.toZFCode.{u} (natZF.{u} m)
      have hp₁J : p₁ ∈ jensen ρ :=
        hrc.pair_mem (Delta0A.toZFCode_mem_jensen hρ ψ₁) (natZF_mem_jensen hρ m)
      have hp₂J : p₂ ∈ jensen ρ :=
        hrc.pair_mem (Delta0A.toZFCode_mem_jensen hρ ψ₂) (natZF_mem_jensen hρ m)
      have hSepJ : (finSeqsOfLen m u).sep (fun t ↦
          pair p₁ t ∈ ψ₁.localSatTable A u → pair p₂ t ∈ ψ₂.localSatTable A u) ∈ jensen ρ :=
        hrc hD0.isRudimentary_sep
          ![finSeqsOfLen m u, p₁, ψ₁.localSatTable A u, p₂, ψ₂.localSatTable A u]
          (fun k ↦ by match k with
            | 0 => exact finSeqsOfLen_mem_jensen hρ hu m
            | 1 => exact hp₁J | 2 => exact ih₁ | 3 => exact hp₂J | 4 => exact ih₂)
      change ({pair (Delta0A.imp ψ₁ ψ₂).toZFCode (natZF m)} : ZFSet.{u}).prod _ ∪ _ ∪ _ ∈ jensen ρ
      rw [hSepEq]
      exact hrc.union_mem (hrc.union_mem
        (hrc.prod_mem (hrc.singleton_mem (hrc.pair_mem (Delta0A.toZFCode_mem_jensen hρ _)
          (natZF_mem_jensen hρ m))) hSepJ) ih₁) ih₂
    | @bdAll m b ψ₁ ih₁ =>
      have hSepEq : (finSeqsOfLen m u).sep
          (fun s ↦ ∃ xs : Fin m → ZFSet.{u}, s = encodeVec xs ∧ (Delta0A.bdAll b ψ₁).Eval A xs) =
          (finSeqsOfLen m u).sep (fun t ↦
            ∀ vb ∈ u, pair (natZF b.val) vb ∈ t →
              ∀ y ∈ vb, ∀ t' ∈ finSeqsOfLen (m + 1) u, IsExt t (natZF m) y t' →
                pair (pair ψ₁.toZFCode (natZF (m + 1))) t' ∈ ψ₁.localSatTable A u) := by
        ext t; simp only [mem_sep]
        refine and_congr_right fun ht ↦ ?_
        obtain ⟨xs, hxsu, rfl⟩ := (mem_finSeqsOfLen_iff m t).mp ht
        constructor
        · rintro ⟨ys, hys, hAll⟩ vb _ hvb y hyb t' ht' hext
          have hxy : ys = xs := funext fun r ↦
            (pair_natZF_mem_encodeVec xs r (ys r)).mp
              (hys ▸ (pair_natZF_mem_encodeVec ys r _).mpr rfl)
          rw [hxy] at hAll
          rw [pair_natZF_mem_encodeVec] at hvb
          rw [hvb] at hyb
          have ht'Eq : t' = encodeVec (Fin.snoc xs y) :=
            (isExt_iff.mp hext).trans (encodeVec_snoc xs y).symm
          rw [pair_mem_localSatTable_iff ψ₁ ψ₁ _ ψ₁.self_mem_subformSet]
          exact ⟨ht', Fin.snoc xs y, ht'Eq, hAll y hyb⟩
        · intro hAll
          refine ⟨xs, rfl, fun y hyb ↦ ?_⟩
          have hyu : y ∈ u := huTr.mem_trans hyb (hxsu b)
          have hsnocu : ∀ i, Fin.snoc (α := fun _ ↦ ZFSet.{u}) xs y i ∈ u := fun i ↦ by
            cases i using Fin.lastCases with
            | last => simpa using hyu
            | cast j => simpa using hxsu j
          have ht'mem : encodeVec (Fin.snoc xs y) ∈ finSeqsOfLen (m + 1) u :=
            (mem_finSeqsOfLen_iff (m + 1) _).mpr ⟨Fin.snoc xs y, hsnocu, rfl⟩
          have hT := hAll (xs b) (hxsu b) ((pair_natZF_mem_encodeVec xs b _).mpr rfl) y hyb
            (encodeVec (Fin.snoc xs y)) ht'mem (isExt_iff.mpr (encodeVec_snoc xs y))
          obtain ⟨_, ys, hys, hψ⟩ :=
            (pair_mem_localSatTable_iff ψ₁ ψ₁ _ ψ₁.self_mem_subformSet).mp hT
          have hxy : ys = Fin.snoc xs y := funext fun r ↦
            (pair_natZF_mem_encodeVec _ r (ys r)).mp
              (hys ▸ (pair_natZF_mem_encodeVec ys r _).mpr rfl)
          exact hxy ▸ hψ
      have hD0 : IsD0 7 (fun zs : Fin 7 → ZFSet.{u} ↦
          ∀ vb ∈ zs 1, pair (zs 2) vb ∈ zs 0 →
            ∀ y ∈ vb, ∀ t' ∈ zs 3, IsExt (zs 0) (zs 4) y t' → pair (zs 5) t' ∈ zs 6) :=
        IsD0.bdAll 1 <| (isD0_pair_mem.relabel ![3, 0, 1]).imp <|
          IsD0.bdAll 0 <| IsD0.bdAll 5 <|
            (isD0_isExt.relabel ![3, 7, 1, 0]).imp (isD0_pair_mem.relabel ![8, 0, 9])
      let p₁ := pair ψ₁.toZFCode.{u} (natZF.{u} (m + 1))
      have hp₁J : p₁ ∈ jensen ρ :=
        hrc.pair_mem (Delta0A.toZFCode_mem_jensen hρ ψ₁) (natZF_mem_jensen hρ (m + 1))
      have hSepJ : (finSeqsOfLen m u).sep (fun t ↦
          ∀ vb ∈ u, pair (natZF b.val) vb ∈ t →
            ∀ y ∈ vb, ∀ t' ∈ finSeqsOfLen (m + 1) u, IsExt t (natZF m) y t' →
              pair p₁ t' ∈ ψ₁.localSatTable A u) ∈ jensen ρ :=
        hrc hD0.isRudimentary_sep
          ![finSeqsOfLen m u, u, natZF b.val, finSeqsOfLen (m + 1) u, natZF m, p₁,
            ψ₁.localSatTable A u]
          (fun k ↦ by match k with
            | 0 => exact finSeqsOfLen_mem_jensen hρ hu m
            | 1 => exact hu
            | 2 => exact natZF_mem_jensen hρ b.val
            | 3 => exact finSeqsOfLen_mem_jensen hρ hu (m + 1)
            | 4 => exact natZF_mem_jensen hρ m
            | 5 => exact hp₁J
            | 6 => exact ih₁)
      change ({pair (Delta0A.bdAll b ψ₁).toZFCode (natZF m)} : ZFSet.{u}).prod _ ∪ _ ∈ jensen ρ
      rw [hSepEq]
      exact hrc.union_mem (hrc.prod_mem (hrc.singleton_mem
        (hrc.pair_mem (Delta0A.toZFCode_mem_jensen hρ _) (natZF_mem_jensen hρ m))) hSepJ) ih₁
  have hF_sat : IsLocalSat u (u.sep (· ∈ A)) D F T := by
    refine ⟨hD_sat, fun ck hck c k hckEq ↦ ?_⟩
    obtain ⟨m, θ, hmM, hθM, hckθ, hsubθ⟩ := hSubInfo φ le_rfl ck hck
    rw [hckθ, pair_inj] at hckEq
    obtain ⟨rfl, rfl⟩ := hckEq
    refine ⟨pair (natZF m) (finSeqsOfLen m u), (mem_domTable_iff M _).mpr ⟨m, hmM, rfl⟩,
      natZF m, finSeqsOfLen m u, rfl, rfl, ?_⟩
    have hT_iff : ∀ (r : ℕ) (η : Delta0A r),
        pair η.toZFCode.{u} (natZF.{u} r) ∈ F →
        ∀ t ∈ finSeqsOfLen r u,
          pair (pair η.toZFCode.{u} (natZF.{u} r)) t ∈ T ↔
            ∃ xs : Fin r → ZFSet.{u}, t = encodeVec xs ∧ η.Eval A xs := by
      intro r η hηF t ht
      rw [pair_mem_localSatTable_iff φ η t hηF]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨ht, h⟩⟩
    cases θ with
    | falsum =>
      refine Or.inl ⟨natZF 0, ∅, rfl, rfl, rfl, fun t ht hT ↦ ?_⟩
      obtain ⟨_, _, hbot⟩ := (hT_iff m .falsum (hckθ ▸ hck) t ht).mp (hckθ ▸ hT)
      exact hbot
    | eq i j =>
      refine Or.inr (Or.inl ⟨natZF 1, pair (natZF i.val) (natZF j.val), rfl, rfl,
        natZF i.val, natZF j.val, rfl, fun t ht ↦ ?_⟩)
      rw [hckθ, hT_iff m (.eq i j) (hckθ ▸ hck) t ht]
      obtain ⟨xs, hxsu, rfl⟩ := (mem_finSeqsOfLen_iff m t).mp ht
      constructor
      · rintro ⟨ys, hys, hEq⟩
        have hxy : ys = xs := funext fun r ↦
          (pair_natZF_mem_encodeVec xs r (ys r)).mp
            (hys ▸ (pair_natZF_mem_encodeVec ys r _).mpr rfl)
        rw [hxy] at hEq
        exact ⟨xs i, hxsu i, (pair_natZF_mem_encodeVec xs i _).mpr rfl,
          (pair_natZF_mem_encodeVec xs j _).mpr hEq⟩
      · rintro ⟨v, _, hi, hj⟩
        rw [pair_natZF_mem_encodeVec] at hi hj
        exact ⟨xs, rfl, hi.symm.trans hj⟩
    | mem i j =>
      refine Or.inr (Or.inr (Or.inl ⟨natZF 2, pair (natZF i.val) (natZF j.val), rfl, rfl,
        natZF i.val, natZF j.val, rfl, fun t ht ↦ ?_⟩))
      rw [hckθ, hT_iff m (.mem i j) (hckθ ▸ hck) t ht]
      obtain ⟨xs, hxsu, rfl⟩ := (mem_finSeqsOfLen_iff m t).mp ht
      constructor
      · rintro ⟨ys, hys, hmem⟩
        have hxy : ys = xs := funext fun r ↦
          (pair_natZF_mem_encodeVec xs r (ys r)).mp
            (hys ▸ (pair_natZF_mem_encodeVec ys r _).mpr rfl)
        rw [hxy] at hmem
        exact ⟨xs i, hxsu i, xs j, hxsu j, (pair_natZF_mem_encodeVec xs i _).mpr rfl,
          (pair_natZF_mem_encodeVec xs j _).mpr rfl, hmem⟩
      · rintro ⟨v₁, _, v₂, _, hi, hj, hmem⟩
        rw [pair_natZF_mem_encodeVec] at hi hj
        exact ⟨xs, rfl, by change xs i ∈ xs j; rwa [← hi, ← hj]⟩
    | pred i =>
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨natZF 3, natZF i.val, rfl, rfl, fun t ht ↦ ?_⟩)))
      rw [hckθ, hT_iff m (.pred i) (hckθ ▸ hck) t ht]
      obtain ⟨xs, hxsu, rfl⟩ := (mem_finSeqsOfLen_iff m t).mp ht
      constructor
      · rintro ⟨ys, hys, hA'⟩
        have hxy : ys = xs := funext fun r ↦
          (pair_natZF_mem_encodeVec xs r (ys r)).mp
            (hys ▸ (pair_natZF_mem_encodeVec ys r _).mpr rfl)
        rw [hxy] at hA'
        exact ⟨xs i, mem_sep.mpr ⟨hxsu i, hA'⟩, (pair_natZF_mem_encodeVec xs i _).mpr rfl⟩
      · rintro ⟨v, hva, hi⟩
        rw [pair_natZF_mem_encodeVec] at hi
        exact ⟨xs, rfl, by change xs i ∈ A; rw [← hi]; exact (mem_sep.mp hva).2⟩
    | imp θ₁ θ₂ =>
      have hF₁ : pair θ₁.toZFCode.{u} (natZF.{u} m) ∈ F :=
        hsubθ _ (mem_insert_of_mem _ (mem_union.mpr (Or.inl θ₁.self_mem_subformSet)))
      have hF₂ : pair θ₂.toZFCode.{u} (natZF.{u} m) ∈ F :=
        hsubθ _ (mem_insert_of_mem _ (mem_union.mpr (Or.inr θ₂.self_mem_subformSet)))
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨natZF 4, pair θ₁.toZFCode θ₂.toZFCode, rfl, rfl,
          θ₁.toZFCode, θ₂.toZFCode, rfl, hF₁, hF₂, fun t ht ↦ ?_⟩))))
      rw [hckθ, hT_iff m (.imp θ₁ θ₂) (hckθ ▸ hck) t ht,
        hT_iff m θ₁ hF₁ t ht, hT_iff m θ₂ hF₂ t ht]
      obtain ⟨xs, _, rfl⟩ := (mem_finSeqsOfLen_iff m t).mp ht
      have huniq : ∀ {η : Delta0A m},
          (∃ ys : Fin m → ZFSet.{u}, encodeVec xs = encodeVec ys ∧ η.Eval A ys) ↔
            η.Eval A xs := by
        intro η
        constructor
        · rintro ⟨ys, hys, h⟩
          have hxy : ys = xs := funext fun r ↦
            (pair_natZF_mem_encodeVec xs r (ys r)).mp
              (hys ▸ (pair_natZF_mem_encodeVec ys r _).mpr rfl)
          exact hxy ▸ h
        · exact fun h ↦ ⟨xs, rfl, h⟩
      rw [huniq, huniq, huniq]; rfl
    | bdAll b θ₁ =>
      have hF₁ : pair θ₁.toZFCode.{u} (natZF.{u} (m + 1)) ∈ F :=
        hsubθ _ (mem_insert_of_mem _ θ₁.self_mem_subformSet)
      have hm1M : m + 1 ≤ M := le_trans θ₁.le_maxArity hθM
      have hInsEq : natZF.{u} (m + 1) = insert (natZF.{u} m) (natZF.{u} m) := natZF_succ m
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨natZF 5, pair (natZF b.val) θ₁.toZFCode, rfl, rfl, natZF b.val, θ₁.toZFCode, rfl,
          pair (natZF (m + 1)) (finSeqsOfLen (m + 1) u),
          (mem_domTable_iff M _).mpr ⟨m + 1, hm1M, rfl⟩,
          natZF (m + 1), finSeqsOfLen (m + 1) u, rfl, hInsEq, hF₁, fun t ht ↦ ?_⟩))))
      rw [hckθ, hT_iff m (.bdAll b θ₁) (hckθ ▸ hck) t ht]
      obtain ⟨xs, hxsu, rfl⟩ := (mem_finSeqsOfLen_iff m t).mp ht
      constructor
      · rintro ⟨ys, hys, hAll⟩ vb _ hvb y hyb t' ht' hext
        have hxy : ys = xs := funext fun r ↦
          (pair_natZF_mem_encodeVec xs r (ys r)).mp
            (hys ▸ (pair_natZF_mem_encodeVec ys r _).mpr rfl)
        rw [hxy] at hAll
        rw [pair_natZF_mem_encodeVec] at hvb
        rw [hvb] at hyb
        have ht'Eq : t' = encodeVec (Fin.snoc xs y) :=
          (isExt_iff.mp hext).trans (encodeVec_snoc xs y).symm
        exact (hT_iff (m + 1) θ₁ hF₁ t' ht').mpr ⟨Fin.snoc xs y, ht'Eq, hAll y hyb⟩
      · intro hAll
        refine ⟨xs, rfl, fun y hyb ↦ ?_⟩
        have hyu : y ∈ u := huTr.mem_trans hyb (hxsu b)
        have hsnocu : ∀ i, Fin.snoc (α := fun _ ↦ ZFSet.{u}) xs y i ∈ u := fun i ↦ by
          cases i using Fin.lastCases with
          | last => simpa using hyu
          | cast j => simpa using hxsu j
        have ht'mem : encodeVec (Fin.snoc xs y) ∈ finSeqsOfLen (m + 1) u :=
          (mem_finSeqsOfLen_iff (m + 1) _).mpr ⟨Fin.snoc xs y, hsnocu, rfl⟩
        have hT := hAll (xs b) (hxsu b) ((pair_natZF_mem_encodeVec xs b _).mpr rfl) y hyb
          (encodeVec (Fin.snoc xs y)) ht'mem (isExt_iff.mpr (encodeVec_snoc xs y))
        obtain ⟨ys, hys, hθ₁⟩ := (hT_iff (m + 1) θ₁ hF₁ _ ht'mem).mp hT
        have hxy : ys = Fin.snoc xs y := funext fun r ↦
          (pair_natZF_mem_encodeVec _ r (ys r)).mp
            (hys ▸ (pair_natZF_mem_encodeVec ys r _).mpr rfl)
        exact hxy ▸ hθ₁
  refine ⟨D, hDJ, F, hFJ, T, hTJ φ, rfl, hF_sat, φ.self_mem_subformSet,
    (mem_domTable_iff M _).mpr ⟨n, φ.le_maxArity, rfl⟩, fun xs hxsu ↦ ?_⟩
  exact isLocalSat_sound huTr rfl hF_sat φ φ.self_mem_subformSet
    ((mem_domTable_iff M _).mpr ⟨n, φ.le_maxArity, rfl⟩) xs hxsu
    ((mem_finSeqsOfLen_iff n _).mpr ⟨xs, hxsu, rfl⟩)

end ZFSet
