module

public import PaperLib.Logic.ReverseMathematics.KleeneGandySelection
public import PaperLib.Logic.ReverseMathematics.SimpleTypeModel

import Mathlib.Tactic.FinCases

/-!
# Kleene Hereditarily Effective Operations (HEO) Model of `Z₂^ω + QF-AC^{0,1} + C_inj`

This module constructs the type structure `TypeStructure.kleeneHEO` of hereditarily effective
operations (HEO) over Kleene's S1--S9 computation trees `KleeneS1S9.KTree` relative to a
noncircular type-2 oracle `TypeStructure.heoBaseOracle` combining Kleene's $(\exists^2)$ with a
second-order Skolem choice evaluator, and proves under standard Lean axioms:
- `TypeStructure.kleeneHEO_isRCA0Omega`: `kleeneHEO` models $\mathsf{RCA}_0^\omega$;
- `TypeStructure.kleeneHEO_modelsExists2`: `kleeneHEO` models $(\exists^2)$;
- `TypeStructure.kleeneHEO_modelsQFAC01`: `kleeneHEO` models $\mathsf{QF\text{-}AC}^{0,1}$ (via
  Gandy selection `kGandySelect` and `kGandySelect_sound`);
- `TypeStructure.kleeneHEO_modelsCInj`: `kleeneHEO` models $\mathsf{C}_{\mathrm{inj}}$ (via
  `KCode.s8Inj` and `kStageInj_inj`);
- `TypeStructure.kleeneHEO_modelsZ2` and `TypeStructure.kleeneHEO_isZ2Omega`: `kleeneHEO` models
  full $\mathsf{Z}_2^\omega$ by Tarski--Vaught reflection on `kleeneHEO.omegaModel`;
- `TypeStructure.normannSanders_z2Omega_models_qfac01_cInj_proved`:
  $\exists M,\; M \vDash \mathsf{Z}_2^\omega \land \mathsf{QF\text{-}AC}^{0,1} \land
  \mathsf{C}_{\mathrm{inj}}$.

## Main declarations

- `TypeStructure.encodeNatVec`, `TypeStructure.decodeNatVec`,
  `TypeStructure.decodeNatVec_encodeNatVec`, `TypeStructure.encodeL2Term`,
  `TypeStructure.decodeL2Term`, `TypeStructure.decodeL2Term_encodeL2Term`,
  `TypeStructure.encodeFullFormula`, `TypeStructure.decodeFullFormula`,
  `TypeStructure.decodeFullFormula_encodeFullFormula`, `TypeStructure.encodeTypedFull`,
  `TypeStructure.decodeTypedFull`, `TypeStructure.decodeTypedFull_encodeTypedFull`.
- `TypeStructure.heoBaseOracle`, `TypeStructure.heoBaseOracle_eq_exists2`,
  `TypeStructure.hasExists2Prefix_heoBaseOracle`, `TypeStructure.heoBaseOracle_skolem`.
- `TypeStructure.HEORel`, `TypeStructure.HEORel.symm`, `TypeStructure.HEORel.trans`,
  `TypeStructure.heoSetoid`, `TypeStructure.kleeneHEO`, `TypeStructure.kleeneHEO_natCarrier`,
  `TypeStructure.kleeneHEO_ofNat`, `TypeStructure.kleeneHEO_toNat_mk`,
  `TypeStructure.kleeneHEO_app_mk`, `TypeStructure.kleeneHEO_evalNat1_iff`,
  `TypeStructure.kleeneHEO_evalApp2_iff`.
- `TypeStructure.kleeneHEO_hasCombinators`, `TypeStructure.kleeneHEO_hasArithOps`,
  `TypeStructure.kleeneHEO_modelsQFIA`, `TypeStructure.kleeneHEO_modelsExists2`,
  `TypeStructure.kleeneHEO_modelsQFAC10`, `TypeStructure.kleeneHEO_modelsCInj`,
  `TypeStructure.kleeneHEO_modelsQFAC01`, `TypeStructure.kleeneHEO_isRCA0Omega`,
  `TypeStructure.kleeneHEO_tarskiVaught`, `TypeStructure.kleeneHEO_modelsZ2`,
  `TypeStructure.kleeneHEO_isACA0Omega`, `TypeStructure.kleeneHEO_isZ2Omega`,
  `TypeStructure.normannSanders_z2Omega_models_qfac01_cInj_proved`.

## Source correspondence

Model-theoretic independence construction for $\mathsf{Z}_2^\omega + \mathsf{QF\text{-}AC}^{0,1} +
\mathsf{C}_{\mathrm{inj}}$ (Normann--Sanders) formalized on `TypeStructure` and `KleeneS1S9.KTree`.
-/

public section

namespace TypeStructure

open scoped SimpleType
open KleeneS1S9

section SyntaxCodecs

/-- Encodes a finite tuple `v : Fin m → ℕ` into `ℕ` by iterated `Nat.pair`. -/
@[expose] def encodeNatVec : {m : ℕ} → (Fin m → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, v => Nat.pair (v 0) (encodeNatVec (v ∘ Fin.succ))

/-- Decodes a natural number code into `Fin m → ℕ`, left inverse to `encodeNatVec`. -/
@[expose] def decodeNatVec : (m : ℕ) → ℕ → Fin m → ℕ
  | 0, _ => Fin.elim0
  | m + 1, c => Fin.cons c.unpair.1 (decodeNatVec m c.unpair.2)

/-- Definitional equation for `encodeNatVec` at length `0`. -/
theorem encodeNatVec_zero (v : Fin 0 → ℕ) : encodeNatVec v = 0 := rfl

/-- Definitional equation for `encodeNatVec` at length `m + 1`. -/
theorem encodeNatVec_succ {m : ℕ} (v : Fin (m + 1) → ℕ) :
    encodeNatVec v = Nat.pair (v 0) (encodeNatVec (v ∘ Fin.succ)) := rfl

/-- Decoding an encoded finite natural tuple recovers the original tuple. -/
@[simp] theorem decodeNatVec_encodeNatVec :
    ∀ {m : ℕ} (v : Fin m → ℕ), decodeNatVec m (encodeNatVec v) = v
  | 0, _ => funext fun i ↦ Fin.elim0 i
  | m + 1, v => by
    ext i; cases i using Fin.cases with
    | zero => simp [encodeNatVec, decodeNatVec]
    | succ j =>
      have ih := congrFun (decodeNatVec_encodeNatVec (v ∘ Fin.succ)) j
      simpa [encodeNatVec, decodeNatVec] using ih

/-- Encodes an `L2Term m` into `ℕ` using `Nat.pair` tags `0..5`. -/
@[expose] def encodeL2Term {m : ℕ} : L2Term m → ℕ
  | .var i => Nat.pair 0 i.val
  | .zero => Nat.pair 1 0
  | .one => Nat.pair 2 0
  | .add t₁ t₂ => Nat.pair 3 (Nat.pair (encodeL2Term t₁) (encodeL2Term t₂))
  | .mul t₁ t₂ => Nat.pair 4 (Nat.pair (encodeL2Term t₁) (encodeL2Term t₂))
  | .exp2 t => Nat.pair 5 (encodeL2Term t)

/-- Decodes a natural number code into `Option (L2Term m)`. -/
def decodeL2Term (m c : ℕ) : Option (L2Term m) :=
  let tag := c.unpair.1; let body := c.unpair.2; have hadd := Nat.unpair_add_le c
  if tag = 0 then if h : body < m then some (.var ⟨body, h⟩) else none
  else if tag = 1 then if body = 0 then some .zero else none
  else if tag = 2 then if body = 0 then some .one else none
  else if h3 : tag = 3 then
    have h₁ : body.unpair.1 < c := lt_of_le_of_lt (Nat.unpair_left_le body) (by omega)
    have h₂ : body.unpair.2 < c := lt_of_le_of_lt (Nat.unpair_right_le body) (by omega)
    do let t₁ ← decodeL2Term m body.unpair.1; let t₂ ← decodeL2Term m body.unpair.2
       pure (.add t₁ t₂)
  else if h4 : tag = 4 then
    have h₁ : body.unpair.1 < c := lt_of_le_of_lt (Nat.unpair_left_le body) (by omega)
    have h₂ : body.unpair.2 < c := lt_of_le_of_lt (Nat.unpair_right_le body) (by omega)
    do let t₁ ← decodeL2Term m body.unpair.1; let t₂ ← decodeL2Term m body.unpair.2
       pure (.mul t₁ t₂)
  else if h5 : tag = 5 then
    have h₁ : body < c := by omega
    (decodeL2Term m body).map L2Term.exp2
  else none
termination_by c

/-- Decoding `encodeL2Term t` recovers `some t`. -/
@[simp] theorem decodeL2Term_encodeL2Term {m : ℕ} (t : L2Term m) :
    decodeL2Term m (encodeL2Term t) = some t := by
  induction t with
  | var i => rw [encodeL2Term, decodeL2Term]; simp [i.isLt]
  | zero => rw [encodeL2Term, decodeL2Term]; simp
  | one => rw [encodeL2Term, decodeL2Term]; simp
  | add _ _ ih₁ ih₂ => rw [encodeL2Term, decodeL2Term]; simp [ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => rw [encodeL2Term, decodeL2Term]; simp [ih₁, ih₂]
  | exp2 _ ih => rw [encodeL2Term, decodeL2Term]; simp [ih]

/-- Encodes a full second-order formula `L2FullFormula m k` into `ℕ` using tags `0..6`. -/
@[expose] def encodeFullFormula : {m k : ℕ} → L2FullFormula m k → ℕ
  | _, _, .falsum => Nat.pair 0 0
  | _, _, .eq t₁ t₂ => Nat.pair 1 (Nat.pair (encodeL2Term t₁) (encodeL2Term t₂))
  | _, _, .le t₁ t₂ => Nat.pair 2 (Nat.pair (encodeL2Term t₁) (encodeL2Term t₂))
  | _, _, .mem j t => Nat.pair 3 (Nat.pair j.val (encodeL2Term t))
  | _, _, .imp φ ψ => Nat.pair 4 (Nat.pair (encodeFullFormula φ) (encodeFullFormula ψ))
  | _, _, .all φ => Nat.pair 5 (encodeFullFormula φ)
  | _, _, .allSet φ => Nat.pair 6 (encodeFullFormula φ)

/-- Decodes a natural number code into `Option (L2FullFormula m k)`. -/
def decodeFullFormula (m k c : ℕ) : Option (L2FullFormula m k) :=
  let tag := c.unpair.1; let body := c.unpair.2; have hadd := Nat.unpair_add_le c
  if tag = 0 then if body = 0 then some .falsum else none
  else if tag = 1 then
    do let t₁ ← decodeL2Term m body.unpair.1; let t₂ ← decodeL2Term m body.unpair.2
       pure (.eq t₁ t₂)
  else if tag = 2 then
    do let t₁ ← decodeL2Term m body.unpair.1; let t₂ ← decodeL2Term m body.unpair.2
       pure (.le t₁ t₂)
  else if tag = 3 then
    if h : body.unpair.1 < k then (decodeL2Term m body.unpair.2).map (.mem ⟨body.unpair.1, h⟩)
    else none
  else if h4 : tag = 4 then
    have h₁ : body.unpair.1 < c := lt_of_le_of_lt (Nat.unpair_left_le body) (by omega)
    have h₂ : body.unpair.2 < c := lt_of_le_of_lt (Nat.unpair_right_le body) (by omega)
    do let φ ← decodeFullFormula m k body.unpair.1; let ψ ← decodeFullFormula m k body.unpair.2
       pure (.imp φ ψ)
  else if h5 : tag = 5 then
    have h₁ : body < c := by omega
    (decodeFullFormula (m + 1) k body).map L2FullFormula.all
  else if h6 : tag = 6 then
    have h₁ : body < c := by omega
    (decodeFullFormula m (k + 1) body).map L2FullFormula.allSet
  else none
termination_by c

/-- Decoding `encodeFullFormula φ` recovers `some φ`. -/
@[simp] theorem decodeFullFormula_encodeFullFormula :
    ∀ {m k : ℕ} (φ : L2FullFormula m k), decodeFullFormula m k (encodeFullFormula φ) = some φ
  | _, _, .falsum => by rw [encodeFullFormula, decodeFullFormula]; simp
  | _, _, .eq _ _ => by rw [encodeFullFormula, decodeFullFormula]; simp
  | _, _, .le _ _ => by rw [encodeFullFormula, decodeFullFormula]; simp
  | _, _, .mem j _ => by rw [encodeFullFormula, decodeFullFormula]; simp [j.isLt]
  | _, _, .imp φ ψ => by
    rw [encodeFullFormula, decodeFullFormula]
    simp [decodeFullFormula_encodeFullFormula φ, decodeFullFormula_encodeFullFormula ψ]
  | _, _, .all φ => by
    rw [encodeFullFormula, decodeFullFormula]; simp [decodeFullFormula_encodeFullFormula φ]
  | _, _, .allSet φ => by
    rw [encodeFullFormula, decodeFullFormula]; simp [decodeFullFormula_encodeFullFormula φ]

/-- Encodes a typed formula `Σ m k : ℕ, L2FullFormula m (k + 1)` into `ℕ`. -/
@[expose] def encodeTypedFull (p : Σ m k : ℕ, L2FullFormula m (k + 1)) : ℕ :=
  Nat.pair p.1 (Nat.pair p.2.1 (encodeFullFormula p.2.2))

/-- Decodes a natural number code into `Option (Σ m k : ℕ, L2FullFormula m (k + 1))`. -/
@[expose] def decodeTypedFull (c : ℕ) : Option (Σ m k : ℕ, L2FullFormula m (k + 1)) :=
  let m := c.unpair.1; let k := c.unpair.2.unpair.1
  (decodeFullFormula m (k + 1) c.unpair.2.unpair.2).map fun ψ ↦ ⟨m, k, ψ⟩

/-- Definitional equation for `encodeTypedFull`. -/
theorem encodeTypedFull_def (p : Σ m k : ℕ, L2FullFormula m (k + 1)) :
    encodeTypedFull p = Nat.pair p.1 (Nat.pair p.2.1 (encodeFullFormula p.2.2)) := rfl

/-- Decoding `encodeTypedFull p` recovers `some p`. -/
@[simp] theorem decodeTypedFull_encodeTypedFull (p : Σ m k : ℕ, L2FullFormula m (k + 1)) :
    decodeTypedFull (encodeTypedFull p) = some p := by
  rcases p with ⟨m, k, ψ⟩
  rw [encodeTypedFull, decodeTypedFull, Nat.unpair_pair]; dsimp only
  rw [Nat.unpair_pair]; dsimp only
  rw [decodeFullFormula_encodeFullFormula]; rfl

private def mapFullParams :
    ∀ {m k k' : ℕ} (_ : Fin k → Fin k'), L2FullFormula m k → L2FullFormula m k'
  | _, _, _, _, .falsum => .falsum
  | _, _, _, _, .eq t₁ t₂ => .eq t₁ t₂
  | _, _, _, _, .le t₁ t₂ => .le t₁ t₂
  | _, _, _, ρ, .mem j t => .mem (ρ j) t
  | _, _, _, ρ, .imp φ ψ => .imp (mapFullParams ρ φ) (mapFullParams ρ ψ)
  | _, _, _, ρ, .all φ => .all (mapFullParams ρ φ)
  | _, _, _, ρ, .allSet φ =>
    .allSet (mapFullParams (Fin.lastCases (Fin.last _) (fun j ↦ Fin.castSucc (ρ j))) φ)

private theorem holds_mapFullParams {M : Type*} [ExpArith M] (𝒮 : Set (Set M)) :
    ∀ {m k k' : ℕ} (ρ : Fin k → Fin k') (φ : L2FullFormula m k)
      (v : Fin m → M) (S : Fin k' → Set M),
      (mapFullParams ρ φ).Holds 𝒮 v S ↔ φ.Holds 𝒮 v (S ∘ ρ)
  | _, _, _, _, .falsum, _, _ => Iff.rfl
  | _, _, _, _, .eq _ _, _, _ => Iff.rfl
  | _, _, _, _, .le _ _, _, _ => Iff.rfl
  | _, _, _, _, .mem _ _, _, _ => Iff.rfl
  | _, _, _, ρ, .imp φ ψ, v, S =>
    imp_congr (holds_mapFullParams 𝒮 ρ φ v S) (holds_mapFullParams 𝒮 ρ ψ v S)
  | _, _, _, ρ, .all φ, v, S =>
    forall_congr' fun x ↦ holds_mapFullParams 𝒮 ρ φ (Fin.snoc v x) S
  | _, _, _, ρ, .allSet φ, v, S =>
    forall₂_congr fun X _ ↦ by
      have h := holds_mapFullParams 𝒮
        (Fin.lastCases (Fin.last _) (fun j ↦ Fin.castSucc (ρ j))) φ v (Fin.snoc S X)
      have hS : Fin.snoc S X ∘ Fin.lastCases (Fin.last _) (fun j ↦ Fin.castSucc (ρ j)) =
          Fin.snoc (S ∘ ρ) X := by
        ext i; cases i using Fin.lastCases <;> simp
      rwa [hS] at h

end SyntaxCodecs

section BaseOracle

/-- Noncircular base type-2 oracle combining Kleene's $(\exists^2)$ on `0`-prefixed sequences
(`g 0 = 0`) with second-order Skolem choice (`g 0 ≠ 0`) decoded from `g 1`, `g 2`, and
`j, y ↦ g (Nat.pair j y + 4) = 1`, evaluated at `g 3`. -/
noncomputable def heoBaseOracle (g : ℕ → ℕ) : ℕ := by
  classical
  exact if g 0 = 0 then kleeneExists2 (fun k ↦ g (k + 1)) else
    match decodeTypedFull (g 1) with
    | none => 0
    | some ⟨m, k, ψ⟩ =>
      let v : Fin m → ℕ := decodeNatVec m (g 2)
      let S : Fin k → Set ℕ := fun j ↦ {y : ℕ | g (Nat.pair j.val y + 4) = 1}
      if h : ∃ X : Set ℕ, ψ.Holds Set.univ v (Fin.snoc S X) then
        if g 3 ∈ Classical.choose h then 1 else 0
      else 0

/-- Evaluation of `heoBaseOracle` on `0`-prefixed sequences. -/
theorem heoBaseOracle_eq_exists2 {g : ℕ → ℕ} (hg : g 0 = 0) :
    heoBaseOracle g = kleeneExists2 (fun k ↦ g (k + 1)) := by
  classical
  dsimp only [heoBaseOracle]
  split_ifs; rfl

/-- `heoBaseOracle` realizes `kleeneExists2` on all `0`-prefixed sequences. -/
theorem hasExists2Prefix_heoBaseOracle : HasExists2Prefix heoBaseOracle := fun _ ↦ rfl

/-- On non-`0`-prefixed sequences encoding `(ψ, v, S)` with witness `hWit`, `heoBaseOracle g`
evaluates the indicator of `g 3 ∈ Classical.choose hWit`. -/
theorem heoBaseOracle_skolem {m k : ℕ} (ψ : L2FullFormula m (k + 1)) (v : Fin m → ℕ)
    (S : Fin k → Set ℕ) (hWit : ∃ X : Set ℕ, ψ.Holds Set.univ v (Fin.snoc S X))
    {g : ℕ → ℕ} (hg0 : g 0 ≠ 0) (hg1 : g 1 = encodeTypedFull ⟨m, k, ψ⟩)
    (hg2 : g 2 = encodeNatVec v)
    (hg4 : ∀ (j : Fin k) (y : ℕ), g (Nat.pair j.val y + 4) = 1 ↔ y ∈ S j) :
    (g 3 ∈ Classical.choose hWit → heoBaseOracle g = 1) ∧
      (g 3 ∉ Classical.choose hWit → heoBaseOracle g = 0) := by
  classical
  dsimp only [heoBaseOracle]
  have hS : (fun j : Fin k ↦ {y : ℕ | g (Nat.pair j.val y + 4) = 1}) = S :=
    funext fun j ↦ Set.ext (hg4 j)
  have hv : decodeNatVec m (g 2) = v := by rw [hg2, decodeNatVec_encodeNatVec]
  split_ifs with h0
  · exact absurd h0 hg0
  · rw [hg1, decodeTypedFull_encodeTypedFull]; dsimp only
    rw [hv, hS]
    by_cases hMem : g 3 ∈ Classical.choose hWit
    · simp [hWit, hMem]
    · simp [hWit, hMem]

end BaseOracle

section HEOCore

/-- Partial equivalence relation defining hereditarily effective operations (HEO) over
`KTree heoBaseOracle (kStageInj heoBaseOracle)` at each finite `SimpleType`. -/
@[expose] def HEORel : SimpleType → ℕ → ℕ → Prop
  | .base, a, b => a = b
  | σ ⇒ τ, e₁, e₂ =>
      ∀ x₁ x₂ : ℕ, HEORel σ x₁ x₂ →
        ∃ y₁ y₂ : ℕ,
          KTree heoBaseOracle (kStageInj heoBaseOracle) e₁ x₁ y₁ ∧
          KTree heoBaseOracle (kStageInj heoBaseOracle) e₂ x₂ y₂ ∧
          HEORel τ y₁ y₂

/-- Definitional characterization of `HEORel` at `.base`. -/
@[simp] theorem heoRel_base_iff {a b : ℕ} : HEORel .base a b ↔ a = b := Iff.rfl

/-- Definitional characterization of `HEORel` at arrow types `σ ⇒ τ`. -/
theorem heoRel_arrow_iff {σ τ : SimpleType} {e₁ e₂ : ℕ} :
    HEORel (σ ⇒ τ) e₁ e₂ ↔
      ∀ x₁ x₂ : ℕ, HEORel σ x₁ x₂ →
        ∃ y₁ y₂ : ℕ,
          KTree heoBaseOracle (kStageInj heoBaseOracle) e₁ x₁ y₁ ∧
          KTree heoBaseOracle (kStageInj heoBaseOracle) e₂ x₂ y₂ ∧
          HEORel τ y₁ y₂ := Iff.rfl

/-- Symmetry of the HEO partial equivalence relation at every type. -/
theorem HEORel.symm : ∀ {σ : SimpleType} {a b : ℕ}, HEORel σ a b → HEORel σ b a
  | .base, _, _, h => Eq.symm h
  | _ ⇒ _, _, _, h => fun x₁ x₂ hx ↦
    let ⟨y₁, y₂, h₁, h₂, hy⟩ := h x₂ x₁ (HEORel.symm hx)
    ⟨y₂, y₁, h₂, h₁, HEORel.symm hy⟩

/-- Transitivity of the HEO partial equivalence relation at every type. -/
theorem HEORel.trans :
    ∀ {σ : SimpleType} {a b c : ℕ}, HEORel σ a b → HEORel σ b c → HEORel σ a c
  | .base, _, _, _, h₁, h₂ => Eq.trans h₁ h₂
  | _ ⇒ _, _, _, _, h₁, h₂ => fun x₁ x₃ hx ↦ by
    have hx11 := HEORel.trans hx (HEORel.symm hx)
    obtain ⟨y₁, y₂, hy₁, hy₂, hr₁⟩ := h₁ x₁ x₁ hx11
    obtain ⟨y₂', y₃, hy₂', hy₃, hr₂⟩ := h₂ x₁ x₃ hx
    obtain rfl : y₂' = y₂ := KTree.det hy₂' hy₂
    exact ⟨y₁, y₃, hy₁, hy₃, HEORel.trans hr₁ hr₂⟩

/-- Setoid on self-related HEO codes `{e : ℕ // HEORel σ e e}` at type `σ`. -/
@[expose] def heoSetoid (σ : SimpleType) : Setoid {e : ℕ // HEORel σ e e} where
  r a b := HEORel σ a.val b.val
  iseqv := ⟨fun x ↦ x.property, fun h ↦ HEORel.symm h, fun h₁ h₂ ↦ HEORel.trans h₁ h₂⟩

private theorem heoAppRaw_spec {σ τ : SimpleType}
    (f : {e : ℕ // HEORel (σ ⇒ τ) e e}) (x : {a : ℕ // HEORel σ a a}) :
    KTree heoBaseOracle (kStageInj heoBaseOracle) f.val x.val (Classical.choose
        (f.property x.val x.val x.property)) :=
  (Classical.choose_spec (Classical.choose_spec (f.property x.val x.val x.property))).1

/-- The hereditarily effective operations (HEO) finite-type structure over `heoBaseOracle`. -/
@[expose] noncomputable def kleeneHEO : TypeStructure where
  natCarrier := ℕ
  expArith := instExpArithNat
  carrier σ := Quotient (heoSetoid σ)
  natEquiv :=
    { toFun := Quotient.lift Subtype.val (fun _ _ h ↦ h)
      invFun := fun n ↦ Quotient.mk (heoSetoid .base) ⟨n, rfl⟩
      left_inv := fun q ↦ Quotient.inductionOn q fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }
  app f x := Quotient.liftOn₂ f x
    (fun f' x' ↦ Quotient.mk (heoSetoid _) ⟨Classical.choose
        (f'.property x'.val x'.val x'.property), by
      have h₁ := Classical.choose_spec (f'.property x'.val x'.val x'.property)
      have h₂ := Classical.choose_spec h₁
      have heq : Classical.choose (f'.property x'.val x'.val x'.property) = Classical.choose h₁ :=
        KTree.det h₂.1 h₂.2.1
      have h22 := h₂.2.2
      rw [← heq] at h22
      exact h22⟩)
    (fun f₁ x₁ f₂ x₂ hf hx ↦ Quotient.sound <| by
      obtain ⟨y₁, y₂, h₁, h₂, hy⟩ := hf x₁.val x₂.val hx
      have heq₁ : Classical.choose (f₁.property x₁.val x₁.val x₁.property) = y₁ :=
        KTree.det (heoAppRaw_spec f₁ x₁) h₁
      have heq₂ : Classical.choose (f₂.property x₂.val x₂.val x₂.property) = y₂ :=
        KTree.det (heoAppRaw_spec f₂ x₂) h₂
      exact heq₁.symm ▸ heq₂.symm ▸ hy)
  app_injective := by
    intro σ τ f₁ f₂ h
    revert h
    refine Quotient.inductionOn₂ f₁ f₂ fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h ↦ ?_
    refine Quotient.sound fun x₁ x₂ hx ↦ ?_
    have hx₁ : HEORel σ x₁ x₁ := HEORel.trans hx (HEORel.symm hx)
    have hEq : HEORel τ (Classical.choose (he₁ x₁ x₁ hx₁))
        (Classical.choose (he₂ x₁ x₁ hx₁)) :=
      Quotient.exact (congrFun h (Quotient.mk (heoSetoid σ) ⟨x₁, hx₁⟩))
    have h₁ := heoAppRaw_spec ⟨e₁, he₁⟩ ⟨x₁, hx₁⟩
    have h₂ := heoAppRaw_spec ⟨e₂, he₂⟩ ⟨x₁, hx₁⟩
    obtain ⟨y₂', y₃, hy₂', hy₃, hy⟩ := he₂ x₁ x₂ hx
    have heq₂ : Classical.choose (he₂ x₁ x₁ hx₁) = y₂' := KTree.det h₂ hy₂'
    rw [heq₂] at hEq
    exact ⟨_, y₃, h₁, hy₃, HEORel.trans hEq hy⟩

/-- Ground carrier of `kleeneHEO` is `ℕ`. -/
@[simp] theorem kleeneHEO_natCarrier : kleeneHEO.natCarrier = ℕ := rfl

/-- Embedding of `n : ℕ` into `kleeneHEO.carrier .base`. -/
@[simp] theorem kleeneHEO_ofNat (n : ℕ) :
    kleeneHEO.ofNat n = Quotient.mk (heoSetoid .base) ⟨n, rfl⟩ := rfl

/-- Projection of a base quotient element in `kleeneHEO` back to `ℕ`. -/
@[simp] theorem kleeneHEO_toNat_mk (n : ℕ) (hn : HEORel .base n n) :
    kleeneHEO.toNat (Quotient.mk (heoSetoid .base) ⟨n, hn⟩) = n := rfl

/-- Application of quotient representatives in `kleeneHEO` given a `KTree` computation. -/
theorem kleeneHEO_app_mk {σ τ : SimpleType} {e : ℕ} (he : HEORel (σ ⇒ τ) e e)
    {x : ℕ} (hx : HEORel σ x x) {y : ℕ} (hy : HEORel τ y y)
    (hkt : KTree heoBaseOracle (kStageInj heoBaseOracle) e x y) :
    kleeneHEO.app (Quotient.mk (heoSetoid (σ ⇒ τ)) ⟨e, he⟩)
      (Quotient.mk (heoSetoid σ) ⟨x, hx⟩) = Quotient.mk (heoSetoid τ) ⟨y, hy⟩ := by
  refine Quotient.sound ?_
  have h0 := heoAppRaw_spec ⟨e, he⟩ ⟨x, hx⟩
  have heq : Classical.choose (he x x hx) = y := KTree.det h0 hkt
  exact heq.symm ▸ hy

/-- Characterization of `kleeneHEO.evalNat1` on code representatives via `KTree`. -/
theorem kleeneHEO_evalNat1_iff {e : ℕ} (he : HEORel (.base ⇒ .base) e e) (x y : ℕ) :
    kleeneHEO.evalNat1 (Quotient.mk (heoSetoid (.base ⇒ .base)) ⟨e, he⟩) x = y ↔
      KTree heoBaseOracle (kStageInj heoBaseOracle) e x y := by
  obtain ⟨y₁, y₂, h₁, _, rfl⟩ := he x x rfl
  have happ : kleeneHEO.app (Quotient.mk (heoSetoid (.base ⇒ .base)) ⟨e, he⟩)
      (kleeneHEO.ofNat x) = Quotient.mk (heoSetoid .base) ⟨y₁, rfl⟩ :=
    kleeneHEO_app_mk he (rfl : HEORel .base x x) (rfl : HEORel .base y₁ y₁) h₁
  have hev : kleeneHEO.evalNat1 (Quotient.mk (heoSetoid (.base ⇒ .base)) ⟨e, he⟩) x = y₁ :=
    congrArg kleeneHEO.toNat happ
  rw [hev]
  exact ⟨fun h ↦ h ▸ h₁, fun h ↦ KTree.det h₁ h⟩

/-- Characterization of `kleeneHEO.evalApp2` on code representatives via `KTree`. -/
theorem kleeneHEO_evalApp2_iff {eG : ℕ} (hG : HEORel ((.base ⇒ .base) ⇒ .base) eG eG)
    {ef : ℕ} (hf : HEORel (.base ⇒ .base) ef ef) (y : ℕ) :
    kleeneHEO.evalApp2 (Quotient.mk (heoSetoid ((.base ⇒ .base) ⇒ .base)) ⟨eG, hG⟩)
      (Quotient.mk (heoSetoid (.base ⇒ .base)) ⟨ef, hf⟩) = y ↔
      KTree heoBaseOracle (kStageInj heoBaseOracle) eG ef y := by
  obtain ⟨y₁, y₂, h₁, _, rfl⟩ := hG ef ef hf
  have happ : kleeneHEO.app (Quotient.mk (heoSetoid ((.base ⇒ .base) ⇒ .base)) ⟨eG, hG⟩)
      (Quotient.mk (heoSetoid (.base ⇒ .base)) ⟨ef, hf⟩) =
        Quotient.mk (heoSetoid .base) ⟨y₁, rfl⟩ :=
    kleeneHEO_app_mk hG hf (rfl : HEORel .base y₁ y₁) h₁
  have hev : kleeneHEO.evalApp2 (Quotient.mk (heoSetoid ((.base ⇒ .base) ⇒ .base)) ⟨eG, hG⟩)
      (Quotient.mk (heoSetoid (.base ⇒ .base)) ⟨ef, hf⟩) = y₁ :=
    congrArg kleeneHEO.toNat happ
  rw [hev]
  exact ⟨fun h ↦ h ▸ h₁, fun h ↦ KTree.det h₁ h⟩

end HEOCore

section HigherOrderPrinciples

private theorem p_fst : Primrec (fun z : ℕ ↦ z.unpair.1) := Primrec.fst.comp Primrec.unpair

private theorem p_snd : Primrec (fun z : ℕ ↦ z.unpair.2) := Primrec.snd.comp Primrec.unpair

private theorem p_snd_fst : Primrec (fun z : ℕ ↦ z.unpair.2.unpair.1) := p_fst.comp p_snd

private theorem p_snd_snd : Primrec (fun z : ℕ ↦ z.unpair.2.unpair.2) := p_snd.comp p_snd

private theorem prPair {f g : ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun z ↦ Nat.pair (f z) (g z)) := Primrec₂.natPair.comp hf hg

private theorem kCode_encode_const (x : ℕ) : (KCode.const x).encode = Nat.pair 5 x := rfl

/-- `TypeStructure.kleeneHEO` satisfies combinatory completeness (`HasCombinators`). -/
theorem kleeneHEO_hasCombinators : kleeneHEO.HasCombinators := by
  refine ⟨fun σ τ ↦ ?_, fun σ τ ρ ↦ ?_⟩
  · have hkP : Primrec (fun x : ℕ ↦ (KCode.const x).encode) :=
      (Primrec₂.natPair.comp (.const 5) Primrec.id).of_eq fun _ ↦ rfl
    let kCode := primrecCode hkP
    have hkRel : HEORel (σ ⇒ τ ⇒ σ) kCode.encode kCode.encode := fun x₁ x₂ hx ↦
      ⟨_, _, kTree_primrecCode hkP x₁, kTree_primrecCode hkP x₂, fun y₁ y₂ _ ↦
        ⟨x₁, x₂, KTree.const, KTree.const, hx⟩⟩
    refine ⟨Quotient.mk (heoSetoid (σ ⇒ τ ⇒ σ)) ⟨kCode.encode, hkRel⟩, fun x y ↦ ?_⟩
    refine Quotient.inductionOn₂ x y fun ⟨ex, hex⟩ ⟨ey, hey⟩ ↦ ?_
    have hconst : HEORel (τ ⇒ σ) (KCode.const ex).encode (KCode.const ex).encode :=
      fun _ _ _ ↦ ⟨ex, ex, KTree.const, KTree.const, hex⟩
    rw [kleeneHEO_app_mk hkRel hex hconst (kTree_primrecCode hkP ex)]
    exact kleeneHEO_app_mk hconst hey hex KTree.const
  · let cXZ : KCode := kCall (prPair (p_fst.comp p_fst) p_snd)
    let cYZ : KCode := kCall (prPair (p_snd.comp p_fst) p_snd)
    let sCore : KCode := .comp .s9 (.pair cXZ cYZ)
    have hS₂ : Primrec (fun xy : ℕ ↦ (KCode.smn sCore xy).encode) :=
      KCode.primrec_encode.comp <| KCode.primrec₂_smn.comp (.const sCore) Primrec.id
    let cS₂ := primrecCode hS₂
    have hS₁ : Primrec (fun x : ℕ ↦ (KCode.smn cS₂ x).encode) :=
      KCode.primrec_encode.comp <| KCode.primrec₂_smn.comp (.const cS₂) Primrec.id
    let sCode := primrecCode hS₁
    have hsCore {x₁ x₂ y₁ y₂ z₁ z₂ : ℕ} (hx : HEORel (σ ⇒ τ ⇒ ρ) x₁ x₂)
        (hy : HEORel (σ ⇒ τ) y₁ y₂) (hz : HEORel σ z₁ z₂) :
        ∃ w₁ w₂, KTree heoBaseOracle (kStageInj heoBaseOracle) sCore.encode
            (Nat.pair (Nat.pair x₁ y₁) z₁) w₁ ∧
          KTree heoBaseOracle (kStageInj heoBaseOracle) sCore.encode
            (Nat.pair (Nat.pair x₂ y₂) z₂) w₂ ∧ HEORel ρ w₁ w₂ := by
      obtain ⟨u₁, u₂, hu₁, hu₂, hu⟩ := hx z₁ z₂ hz
      obtain ⟨v₁, v₂, hv₁, hv₂, hv⟩ := hy z₁ z₂ hz
      obtain ⟨w₁, w₂, hw₁, hw₂, hw⟩ := hu v₁ v₂ hv
      refine ⟨w₁, w₂, ?_, ?_, hw⟩
      · simp only [sCore, KTree.comp_iff, KTree.pair_iff, cXZ, cYZ, kTree_kCall_iff,
          Nat.unpair_pair, KTree.s9_iff]
        exact ⟨Nat.pair u₁ v₁, ⟨u₁, v₁, hu₁, hv₁, rfl⟩, by simpa using hw₁⟩
      · simp only [sCore, KTree.comp_iff, KTree.pair_iff, cXZ, cYZ, kTree_kCall_iff,
          Nat.unpair_pair, KTree.s9_iff]
        exact ⟨Nat.pair u₂ v₂, ⟨u₂, v₂, hu₂, hv₂, rfl⟩, by simpa using hw₂⟩
    have hsRel : HEORel ((σ ⇒ τ ⇒ ρ) ⇒ (σ ⇒ τ) ⇒ σ ⇒ ρ) sCode.encode sCode.encode := by
      intro x₁ x₂ hx
      refine ⟨_, _, kTree_primrecCode hS₁ x₁, kTree_primrecCode hS₁ x₂, fun y₁ y₂ hy ↦ ?_⟩
      refine ⟨_, _, (KTree.smn).mpr (kTree_primrecCode hS₂ (Nat.pair x₁ y₁)),
        (KTree.smn).mpr (kTree_primrecCode hS₂ (Nat.pair x₂ y₂)), fun z₁ z₂ hz ↦ ?_⟩
      obtain ⟨w₁, w₂, hw₁, hw₂, hw⟩ := hsCore hx hy hz
      exact ⟨w₁, w₂, (KTree.smn).mpr hw₁, (KTree.smn).mpr hw₂, hw⟩
    refine ⟨Quotient.mk (heoSetoid _) ⟨sCode.encode, hsRel⟩, fun x y z ↦ ?_⟩
    refine Quotient.inductionOn₃ x y z fun ⟨ex, hex⟩ ⟨ey, hey⟩ ⟨ez, hez⟩ ↦ ?_
    obtain ⟨u, u', hu, hu', huRel⟩ := hex ez ez hez
    have hu_eq : u' = u := KTree.det hu' hu
    rw [hu_eq] at huRel
    obtain ⟨v, v', hv, hv', hvRel⟩ := hey ez ez hez
    have hv_eq : v' = v := KTree.det hv' hv
    rw [hv_eq] at hvRel
    obtain ⟨w, w', hw, hw', hwRel⟩ := huRel v v hvRel
    have hw_eq : w' = w := KTree.det hw' hw
    rw [hw_eq] at hwRel
    have hsCoreW : KTree heoBaseOracle (kStageInj heoBaseOracle) sCore.encode
        (Nat.pair (Nat.pair ex ey) ez) w := by
      simp only [sCore, KTree.comp_iff, KTree.pair_iff, cXZ, cYZ, kTree_kCall_iff,
        Nat.unpair_pair, KTree.s9_iff]
      exact ⟨Nat.pair u v, ⟨u, v, hu, hv, rfl⟩, by simpa using hw⟩
    have h₁ : HEORel ((σ ⇒ τ) ⇒ σ ⇒ ρ) (KCode.smn cS₂ ex).encode (KCode.smn cS₂ ex).encode :=
      fun y₁ y₂ hy ↦ ⟨_, _, (KTree.smn).mpr (kTree_primrecCode hS₂ _),
        (KTree.smn).mpr (kTree_primrecCode hS₂ _), fun z₁ z₂ hz ↦
          let ⟨w₁, w₂, hw₁, hw₂, hw'⟩ := hsCore hex hy hz
          ⟨w₁, w₂, (KTree.smn).mpr hw₁, (KTree.smn).mpr hw₂, hw'⟩⟩
    have h₂ : HEORel (σ ⇒ ρ) (KCode.smn sCore (Nat.pair ex ey)).encode
        (KCode.smn sCore (Nat.pair ex ey)).encode := fun z₁ z₂ hz ↦
      let ⟨w₁, w₂, hw₁, hw₂, hw'⟩ := hsCore hex hey hz
      ⟨w₁, w₂, (KTree.smn).mpr hw₁, (KTree.smn).mpr hw₂, hw'⟩
    rw [kleeneHEO_app_mk hsRel hex h₁ (kTree_primrecCode hS₁ ex),
      kleeneHEO_app_mk h₁ hey h₂ ((KTree.smn).mpr (kTree_primrecCode hS₂ (Nat.pair ex ey))),
      kleeneHEO_app_mk h₂ hez hwRel ((KTree.smn).mpr hsCoreW),
      kleeneHEO_app_mk hex hez huRel hu, kleeneHEO_app_mk hey hez hvRel hv,
      kleeneHEO_app_mk huRel hvRel hwRel hw]

private noncomputable def primrec2Op {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) :
    {e : ℕ // HEORel (.base ⇒ .base ⇒ .base) e e} :=
  let baseCode := primrecCode (Primrec₂.unpaired.mpr hf)
  have hCur : Primrec (fun x : ℕ ↦ (KCode.smn baseCode x).encode) :=
    KCode.primrec_encode.comp <| KCode.primrec₂_smn.comp (.const baseCode) Primrec.id
  ⟨(primrecCode hCur).encode, fun x₁ x₂ hx ↦ by
    subst hx
    refine ⟨_, _, kTree_primrecCode hCur x₁, kTree_primrecCode hCur x₁, fun y₁ y₂ hy ↦ ?_⟩
    subst hy
    have hb : KTree heoBaseOracle (kStageInj heoBaseOracle) (KCode.smn baseCode x₁).encode y₁
        (f x₁ y₁) :=
      (KTree.smn).mpr (by rw [kTree_primrecCode_iff]; simp [Nat.unpaired])
    exact ⟨f x₁ y₁, f x₁ y₁, hb, hb, rfl⟩⟩

private theorem toNat_app_primrec2Op {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) (x y : ℕ) :
    kleeneHEO.toNat (kleeneHEO.app (kleeneHEO.app (Quotient.mk (heoSetoid _) (primrec2Op hf))
      (kleeneHEO.ofNat x)) (kleeneHEO.ofNat y)) = f x y := by
  let baseCode := primrecCode (Primrec₂.unpaired.mpr hf)
  have hCur : Primrec (fun z : ℕ ↦ (KCode.smn baseCode z).encode) :=
    KCode.primrec_encode.comp <| KCode.primrec₂_smn.comp (.const baseCode) Primrec.id
  have hSmn : HEORel (.base ⇒ .base) (KCode.smn baseCode x).encode
      (KCode.smn baseCode x).encode := fun y₁ y₂ hy ↦ by
    subst hy
    have hb : KTree heoBaseOracle (kStageInj heoBaseOracle) (KCode.smn baseCode x).encode y₁
        (f x y₁) :=
      (KTree.smn).mpr (by rw [kTree_primrecCode_iff]; simp [Nat.unpaired])
    exact ⟨f x y₁, f x y₁, hb, hb, rfl⟩
  have hb : KTree heoBaseOracle (kStageInj heoBaseOracle) (KCode.smn baseCode x).encode y
      (f x y) :=
    (KTree.smn).mpr (by rw [kTree_primrecCode_iff]; simp [Nat.unpaired])
  rw [kleeneHEO_ofNat, kleeneHEO_ofNat,
    kleeneHEO_app_mk (primrec2Op hf).property (rfl : HEORel .base x x) hSmn
        (kTree_primrecCode hCur x),
    kleeneHEO_app_mk hSmn (rfl : HEORel .base y y) (rfl : HEORel .base (f x y) (f x y)) hb]
  rfl

/-- `TypeStructure.kleeneHEO` provides primitive-recursive arithmetic operations (`HasArithOps`).
-/
theorem kleeneHEO_hasArithOps : kleeneHEO.HasArithOps := by
  have hPow : Primrec (fun n : ℕ ↦ 2 ^ n) :=
    ((Primrec.nat_iff.mpr Nat.Primrec.pow).comp
      (Primrec₂.natPair.comp (.const 2) Primrec.id)).of_eq fun n ↦ by simp [Nat.unpaired]
  have hEq : Primrec₂ (fun x y : ℕ ↦ if x = y then 1 else 0) :=
    Primrec₂.mk <| Primrec.ite (Primrec.eq.comp p_fst p_snd) (.const 1) (.const 0)
  have hLe : Primrec₂ (fun x y : ℕ ↦ if x ≤ y then 1 else 0) :=
    Primrec₂.mk <| Primrec.ite (Primrec.nat_le.comp p_fst p_snd) (.const 1) (.const 0)
  have heExp2 : HEORel (.base ⇒ .base) (primrecCode hPow).encode (primrecCode hPow).encode :=
    fun x₁ x₂ hx ↦ hx ▸ ⟨2 ^ x₁, 2 ^ x₁, kTree_primrecCode hPow x₁,
      kTree_primrecCode hPow x₁, rfl⟩
  let cCond : KCode := primrecCode p_snd_snd
  let cZero : KCode := primrecCode (p_fst.comp p_snd_fst)
  let cPrev : KCode := kCall (prPair p_fst (Primrec.nat_sub.comp p_snd_snd (.const 1)))
  let cStepK : KCode := kCall (prPair (p_snd.comp (p_snd_fst.comp p_fst))
    (Primrec.nat_sub.comp (p_snd_snd.comp p_fst) (.const 1)))
  let cStepApp : KCode := kCall (prPair p_snd (p_snd.comp p_fst))
  let recBody : KCode := kIfZero cCond cZero (kLet cPrev (kLet cStepK cStepApp))
  have hFix : Primrec (fun a : ℕ ↦ (kleeneParamFixCode recBody.encode a).encode) :=
    primrec₂_kleeneParamFixCode_encode.comp (.const recBody.encode) Primrec.id
  let recInner : KCode := primrecCode hFix
  have hMid : Primrec (fun z : ℕ ↦ (KCode.smn recInner z).encode) :=
    KCode.primrec_encode.comp <| KCode.primrec₂_smn.comp (.const recInner) Primrec.id
  let natRec0Code : KCode := primrecCode hMid
  have hrecEval : ∀ (z₁ z₂ : ℕ), z₁ = z₂ →
      ∀ (e₁ e₂ : ℕ), HEORel (.base ⇒ .base ⇒ .base) e₁ e₂ → ∀ n : ℕ,
        ∃ y₁ y₂,
          KTree heoBaseOracle (kStageInj heoBaseOracle)
            (kleeneParamFixCode recBody.encode (Nat.pair z₁ e₁)).encode n y₁ ∧
          KTree heoBaseOracle (kStageInj heoBaseOracle)
            (kleeneParamFixCode recBody.encode (Nat.pair z₂ e₂)).encode n y₂ ∧ y₁ = y₂ := by
    intro z₁ z₂ hz e₁ e₂ he n; subst hz
    induction n with
    | zero =>
      refine ⟨z₁, z₁, ?_, ?_, rfl⟩
      · rw [kleene_recursion_theorem_param₂]; dsimp only [recBody]
        exact kTree_kIfZero_iff.mpr ⟨0, by simp [cCond], .inl ⟨rfl, by simp [cZero]⟩⟩
      · rw [kleene_recursion_theorem_param₂]; dsimp only [recBody]
        exact kTree_kIfZero_iff.mpr ⟨0, by simp [cCond], .inl ⟨rfl, by simp [cZero]⟩⟩
    | succ k ih =>
      obtain ⟨r₁, r₂, hr₁, hr₂, rfl⟩ := ih
      obtain ⟨s₁, s₂, hs₁, hs₂, hs⟩ := he k k rfl
      obtain ⟨y₁, y₂, hy₁, hy₂, rfl⟩ := hs r₁ r₁ rfl
      refine ⟨y₁, y₁, ?_, ?_, rfl⟩
      · rw [kleene_recursion_theorem_param₂]; dsimp only [recBody]
        refine kTree_kIfZero_iff.mpr ⟨k + 1, by simp [cCond], .inr ⟨Nat.succ_ne_zero k, ?_⟩⟩
        refine kTree_kLet_iff.mpr ⟨r₁, (kTree_kCall_iff _).mpr (by simpa using hr₁),
          kTree_kLet_iff.mpr ⟨s₁, (kTree_kCall_iff _).mpr (by simpa using hs₁),
            (kTree_kCall_iff _).mpr (by simpa using hy₁)⟩⟩
      · rw [kleene_recursion_theorem_param₂]; dsimp only [recBody]
        refine kTree_kIfZero_iff.mpr ⟨k + 1, by simp [cCond], .inr ⟨Nat.succ_ne_zero k, ?_⟩⟩
        refine kTree_kLet_iff.mpr ⟨r₁, (kTree_kCall_iff _).mpr (by simpa using hr₂),
          kTree_kLet_iff.mpr ⟨s₂, (kTree_kCall_iff _).mpr (by simpa using hs₂),
            (kTree_kCall_iff _).mpr (by simpa using hy₂)⟩⟩
  have hSmnInner : ∀ z, HEORel ((.base ⇒ .base ⇒ .base) ⇒ .base ⇒ .base)
      (KCode.smn recInner z).encode (KCode.smn recInner z).encode := fun z e₁ e₂ he ↦
    ⟨_, _, (KTree.smn).mpr (kTree_primrecCode hFix (Nat.pair z e₁)),
      (KTree.smn).mpr (kTree_primrecCode hFix (Nat.pair z e₂)),
      fun n₁ n₂ hn ↦ hn ▸ hrecEval z z rfl e₁ e₂ he n₁⟩
  have hNatRecRel : HEORel (.base ⇒ (.base ⇒ .base ⇒ .base) ⇒ .base ⇒ .base)
      natRec0Code.encode natRec0Code.encode := fun z₁ z₂ hz ↦ hz ▸
    ⟨_, _, kTree_primrecCode hMid z₁, kTree_primrecCode hMid z₁, fun e₁ e₂ he ↦
      ⟨_, _, (KTree.smn).mpr (kTree_primrecCode hFix (Nat.pair z₁ e₁)),
        (KTree.smn).mpr (kTree_primrecCode hFix (Nat.pair z₁ e₂)),
        fun n₁ n₂ hn ↦ hn ▸ hrecEval z₁ z₁ rfl e₁ e₂ he n₁⟩⟩
  refine ⟨⟨kleeneHEO.ofNat 0, rfl⟩, ⟨kleeneHEO.ofNat 1, rfl⟩,
    ⟨Quotient.mk (heoSetoid _) (primrec2Op Primrec.nat_add), toNat_app_primrec2Op Primrec.nat_add⟩,
    ⟨Quotient.mk (heoSetoid _) (primrec2Op Primrec.nat_mul), toNat_app_primrec2Op Primrec.nat_mul⟩,
    ⟨Quotient.mk (heoSetoid _) ⟨(primrecCode hPow).encode, heExp2⟩, fun (x : ℕ) ↦ ?_⟩,
    ⟨Quotient.mk (heoSetoid _) (primrec2Op hEq), fun (x y : ℕ) ↦ ?_⟩,
    ⟨Quotient.mk (heoSetoid _) (primrec2Op hLe), fun (x y : ℕ) ↦ ?_⟩,
    ⟨Quotient.mk (heoSetoid _) ⟨natRec0Code.encode, hNatRecRel⟩, fun z step ↦ ?_⟩⟩
  · exact (kleeneHEO_evalNat1_iff heExp2 x (2 ^ x)).mpr (kTree_primrecCode hPow x)
  · rw [toNat_app_primrec2Op hEq x y]
    change (if x = y then (1 : ℕ) else 0) ≤ (1 : ℕ) ∧
      ((if x = y then (1 : ℕ) else 0) = (1 : ℕ) ↔ x = y)
    split_ifs with h <;> simp [h]
  · rw [toNat_app_primrec2Op hLe x y]
    change (if x ≤ y then (1 : ℕ) else 0) ≤ (1 : ℕ) ∧
      ((if x ≤ y then (1 : ℕ) else 0) = (1 : ℕ) ↔ x ≤ y)
    split_ifs with h <;> simp [h]
  · refine Quotient.inductionOn₂ z step fun ⟨ez, hez⟩ ⟨es, hes⟩ ↦ ?_
    have hfor : HEORel (.base ⇒ .base) (kleeneParamFixCode recBody.encode (Nat.pair ez es)).encode
        (kleeneParamFixCode recBody.encode (Nat.pair ez es)).encode :=
      fun n₁ n₂ hn ↦ hn ▸ hrecEval ez ez rfl es es hes n₁
    have hAppFix : kleeneHEO.app (kleeneHEO.app (Quotient.mk (heoSetoid _)
          ⟨natRec0Code.encode, hNatRecRel⟩) (Quotient.mk (heoSetoid _) ⟨ez, hez⟩))
          (Quotient.mk (heoSetoid _) ⟨es, hes⟩) =
        Quotient.mk (heoSetoid _) ⟨(kleeneParamFixCode recBody.encode (Nat.pair ez es)).encode,
          hfor⟩ := by
      rw [kleeneHEO_app_mk hNatRecRel hez (hSmnInner ez) (kTree_primrecCode hMid ez),
        kleeneHEO_app_mk (hSmnInner ez) hes hfor
          ((KTree.smn).mpr (kTree_primrecCode hFix (Nat.pair ez es)))]
    rw [hAppFix]
    constructor
    · change kleeneHEO.app _ (Quotient.mk (heoSetoid .base) ⟨0, rfl⟩) = _
      rw [kleeneHEO_app_mk hfor (rfl : HEORel .base 0 0) hez]
      rw [kleene_recursion_theorem_param₂]; dsimp only [recBody]
      exact kTree_kIfZero_iff.mpr ⟨0, by simp [cCond], .inl ⟨rfl, by simp [cZero]⟩⟩
    · intro (n : ℕ)
      obtain ⟨r, r', hr, hr', hr_eq⟩ := hrecEval ez ez rfl es es hes n
      obtain ⟨s, s', hs, hs', hsRel⟩ := hes n n rfl
      have hs_eq : s' = s := KTree.det hs' hs
      rw [hs_eq] at hsRel
      obtain ⟨y, y', hy, hy', _⟩ := hsRel r r rfl
      have hStepRec : KTree heoBaseOracle (kStageInj heoBaseOracle)
          (kleeneParamFixCode recBody.encode (Nat.pair ez es)).encode (n + 1) y := by
        rw [kleene_recursion_theorem_param₂]; dsimp only [recBody]
        refine kTree_kIfZero_iff.mpr ⟨n + 1, by simp [cCond], .inr ⟨Nat.succ_ne_zero n, ?_⟩⟩
        refine kTree_kLet_iff.mpr ⟨r, (kTree_kCall_iff _).mpr (by simpa using hr),
          kTree_kLet_iff.mpr ⟨s, (kTree_kCall_iff _).mpr (by simpa using hs),
            (kTree_kCall_iff _).mpr (by simpa using hy)⟩⟩
      change kleeneHEO.app _ (Quotient.mk (heoSetoid .base) ⟨n + 1, rfl⟩) =
        kleeneHEO.app (kleeneHEO.app _ (Quotient.mk (heoSetoid .base) ⟨n, rfl⟩))
          (kleeneHEO.app _ (Quotient.mk (heoSetoid .base) ⟨n, rfl⟩))
      rw [kleeneHEO_app_mk hfor (rfl : HEORel .base (n + 1) (n + 1))
          (rfl : HEORel .base y y) hStepRec,
        kleeneHEO_app_mk hfor (rfl : HEORel .base n n) (rfl : HEORel .base r r) hr,
        kleeneHEO_app_mk hes (rfl : HEORel .base n n) hsRel hs,
        kleeneHEO_app_mk hsRel (rfl : HEORel .base r r) (rfl : HEORel .base y y) hy]

/-- `TypeStructure.kleeneHEO` models quantifier-free induction ($\mathsf{QF\text{-}IA}$). -/
theorem kleeneHEO_modelsQFIA : kleeneHEO.ModelsQFIA := fun P h0 hstep n ↦ by
  induction n with | zero => exact h0 | succ k ih => exact hstep k ih

/-- `TypeStructure.kleeneHEO` models Kleene's existential quantifier $(\exists^2)$. -/
theorem kleeneHEO_modelsExists2 : kleeneHEO.ModelsExists2 := by
  let eCode := kExists2Shift .s9
  have heRel : HEORel ((.base ⇒ .base) ⇒ .base) eCode.encode eCode.encode := by
    intro e₁ e₂ he
    choose g₁ g₂ h₁ h₂ hg using fun k : ℕ ↦ he k k rfl
    have hgEq : g₁ = g₂ := funext hg
    have ht₁ := kTree_kExists2Shift hasExists2Prefix_heoBaseOracle
      (Finj := kStageInj heoBaseOracle) (x := e₁) fun k ↦ KTree.s9 (h₁ k)
    have ht₂ := kTree_kExists2Shift hasExists2Prefix_heoBaseOracle
      (Finj := kStageInj heoBaseOracle) (x := e₂) fun k ↦ KTree.s9 (h₂ k)
    exact ⟨kleeneExists2 g₁, kleeneExists2 g₂, ht₁, ht₂, by rw [hgEq]; rfl⟩
  refine ⟨Quotient.mk (heoSetoid _) ⟨eCode.encode, heRel⟩, fun f ↦ ?_, fun f ↦ ?_⟩ <;>
    refine Quotient.inductionOn f (fun ⟨ef, hef⟩ ↦ ?_)
  · have ht : KTree heoBaseOracle (kStageInj heoBaseOracle) eCode.encode ef
        (kleeneExists2 fun k ↦ kleeneHEO.evalNat1 (Quotient.mk (heoSetoid _) ⟨ef, hef⟩) k) :=
      kTree_kExists2Shift hasExists2Prefix_heoBaseOracle fun k ↦
        KTree.s9 ((kleeneHEO_evalNat1_iff hef k _).mp rfl)
    rw [(kleeneHEO_evalApp2_iff heRel hef _).mpr ht]
    exact kleeneExists2_le_one _
  · have ht : KTree heoBaseOracle (kStageInj heoBaseOracle) eCode.encode ef
        (kleeneExists2 fun k ↦ kleeneHEO.evalNat1 (Quotient.mk (heoSetoid _) ⟨ef, hef⟩) k) :=
      kTree_kExists2Shift hasExists2Prefix_heoBaseOracle fun k ↦
        KTree.s9 ((kleeneHEO_evalNat1_iff hef k _).mp rfl)
    rw [(kleeneHEO_evalApp2_iff heRel hef _).mpr ht]
    exact kleeneExists2_eq_zero_iff _

/-- `TypeStructure.kleeneHEO` models $\mathsf{QF\text{-}AC}^{1,0}$ via `totalSearchCode`. -/
theorem kleeneHEO_modelsQFAC10 : kleeneHEO.ModelsQFAC10 := by
  classical
  intro P htot
  refine Quotient.inductionOn P (fun ⟨eP, heP⟩ ↦ ?_) htot
  intro htot
  let Pq := Quotient.mk (heoSetoid ((.base ⇒ .base) ⇒ .base ⇒ .base)) ⟨eP, heP⟩
  let pStep : KCode := .comp .s9 (.pair (.comp .s9 (.pair (.const eP) .left)) .right)
  let YCode : KCode := KCode.smn totalSearchCode pStep.encode
  have hpStep : ∀ {ef : ℕ} (hef : HEORel (.base ⇒ .base) ef ef) (k : ℕ),
      KTree heoBaseOracle (kStageInj heoBaseOracle) pStep.encode (Nat.pair ef k)
        (kleeneHEO.evalNat1 (kleeneHEO.app Pq (Quotient.mk (heoSetoid _) ⟨ef, hef⟩)) k) := by
    intro ef hef k
    obtain ⟨ePf, ePf', hPf, hPf', hePf⟩ := heP ef ef hef
    have heq : ePf' = ePf := KTree.det hPf' hPf
    rw [heq] at hePf
    have happ : kleeneHEO.app Pq (Quotient.mk (heoSetoid _) ⟨ef, hef⟩) =
        Quotient.mk (heoSetoid _) ⟨ePf, hePf⟩ := kleeneHEO_app_mk heP hef hePf hPf
    rw [happ]
    have hk : KTree heoBaseOracle (kStageInj heoBaseOracle) ePf k _ :=
      (kleeneHEO_evalNat1_iff hePf k _).mp rfl
    exact KTree.comp (KTree.pair (KTree.comp (KTree.pair KTree.const KTree.left)
      (KTree.s9 (by simpa using hPf))) KTree.right) (KTree.s9 (by simpa using hk))
  have hMin : ∀ {ef : ℕ} (hef : HEORel (.base ⇒ .base) ef ef),
      ∃ m : ℕ, KTree heoBaseOracle (kStageInj heoBaseOracle) YCode.encode ef m ∧
        kleeneHEO.evalNat1 (kleeneHEO.app Pq (Quotient.mk (heoSetoid _) ⟨ef, hef⟩)) m = 0 ∧
        ∀ t < m,
          kleeneHEO.evalNat1 (kleeneHEO.app Pq (Quotient.mk (heoSetoid _) ⟨ef, hef⟩)) t ≠ 0 := by
    intro ef hef
    have hex := htot (Quotient.mk (heoSetoid _) ⟨ef, hef⟩)
    let m := Nat.find hex
    refine ⟨m, ?_, Nat.find_spec hex, fun t ht ↦ Nat.find_min hex ht⟩
    exact (KTree.smn).mpr <| kleene_total_search_of_min heoBaseOracle (kStageInj heoBaseOracle)
      (Nat.find_spec hex ▸ hpStep hef m) fun t ht ↦
        ⟨_, Nat.find_min hex ht, hpStep hef t⟩
  have hYRel : HEORel ((.base ⇒ .base) ⇒ .base) YCode.encode YCode.encode := by
    intro e₁ e₂ he
    have he₁ := HEORel.trans he (HEORel.symm he)
    have he₂ := HEORel.trans (HEORel.symm he) he
    have hq : (Quotient.mk (heoSetoid (.base ⇒ .base)) ⟨e₁, he₁⟩) =
        Quotient.mk (heoSetoid (.base ⇒ .base)) ⟨e₂, he₂⟩ := Quotient.sound he
    obtain ⟨m₁, hm₁, hm1_0, hm1_min⟩ := hMin he₁
    obtain ⟨m₂, hm₂, hm2_0, hm2_min⟩ := hMin he₂
    rw [hq] at hm1_0 hm1_min
    have heqm : m₁ = m₂ := by
      rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
      · exact absurd hm1_0 (hm2_min m₁ hlt)
      · rfl
      · exact absurd hm2_0 (hm1_min m₂ hgt)
    exact ⟨m₁, m₂, hm₁, hm₂, heqm⟩
  refine ⟨Quotient.mk (heoSetoid _) ⟨YCode.encode, hYRel⟩, fun f ↦ ?_⟩
  refine Quotient.inductionOn f fun ⟨ef, hef⟩ ↦ ?_
  obtain ⟨m, hm, hm0, _⟩ := hMin hef
  have hm_eq : kleeneHEO.toNat
      (kleeneHEO.app (Quotient.mk (heoSetoid _) ⟨YCode.encode, hYRel⟩)
        (Quotient.mk (heoSetoid _) ⟨ef, hef⟩)) = m := by
    rw [kleeneHEO_app_mk hYRel hef (rfl : HEORel .base m m) hm]; rfl
  rw [hm_eq]; exact hm0

/-- `TypeStructure.kleeneHEO` models $\mathsf{C}_{\mathrm{inj}}$ via `KCode.s8Inj .s9` and
`kStageInj_inj`. -/
theorem kleeneHEO_modelsCInj : kleeneHEO.ModelsCInj := by
  let phiCode : KCode := .s8Inj .s9
  have hPhiRel : HEORel ((.base ⇒ .base) ⇒ .base) phiCode.encode phiCode.encode := by
    intro e₁ e₂ he
    choose g₁ g₂ h₁ h₂ hg using fun k : ℕ ↦ he k k rfl
    have hgEq : g₁ = g₂ := funext hg
    exact ⟨kStageInj heoBaseOracle g₁, kStageInj heoBaseOracle g₂,
      KTree.s8Inj (fun k ↦ KTree.s9 (h₁ k)),
      KTree.s8Inj (fun k ↦ KTree.s9 (h₂ k)), by rw [hgEq]; rfl⟩
  refine ⟨Quotient.mk (heoSetoid _) ⟨phiCode.encode, hPhiRel⟩, fun f g _ _ hfg ↦ ?_⟩
  refine Quotient.inductionOn₂ f g (fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hfg ↦ ?_) hfg
  let f₁ := Quotient.mk (heoSetoid (.base ⇒ .base)) ⟨e₁, he₁⟩
  let f₂ := Quotient.mk (heoSetoid (.base ⇒ .base)) ⟨e₂, he₂⟩
  have hev₁ : KTree heoBaseOracle (kStageInj heoBaseOracle) phiCode.encode e₁
      (kStageInj heoBaseOracle (kleeneHEO.evalNat1 f₁)) :=
    KTree.s8Inj fun k ↦ KTree.s9 ((kleeneHEO_evalNat1_iff he₁ k _).mp rfl)
  have hev₂ : KTree heoBaseOracle (kStageInj heoBaseOracle) phiCode.encode e₂
      (kStageInj heoBaseOracle (kleeneHEO.evalNat1 f₂)) :=
    KTree.s8Inj fun k ↦ KTree.s9 ((kleeneHEO_evalNat1_iff he₂ k _).mp rfl)
  have hEqVal := congrArg kleeneHEO.toNat hfg
  have happ₁ : kleeneHEO.app (Quotient.mk (heoSetoid _) ⟨phiCode.encode, hPhiRel⟩)
      (Quotient.mk (heoSetoid _) ⟨e₁, he₁⟩) =
      Quotient.mk (heoSetoid .base) ⟨kStageInj heoBaseOracle (kleeneHEO.evalNat1 f₁), rfl⟩ :=
    kleeneHEO_app_mk hPhiRel he₁ (rfl : HEORel .base _ _) hev₁
  have happ₂ : kleeneHEO.app (Quotient.mk (heoSetoid _) ⟨phiCode.encode, hPhiRel⟩)
      (Quotient.mk (heoSetoid _) ⟨e₂, he₂⟩) =
      Quotient.mk (heoSetoid .base) ⟨kStageInj heoBaseOracle (kleeneHEO.evalNat1 f₂), rfl⟩ :=
    kleeneHEO_app_mk hPhiRel he₂ (rfl : HEORel .base _ _) hev₂
  rw [happ₁, happ₂] at hEqVal
  have hEqVal' : kStageInj heoBaseOracle (kleeneHEO.evalNat1 f₁) =
      kStageInj heoBaseOracle (kleeneHEO.evalNat1 f₂) := hEqVal
  have hComp : ∀ {ef : ℕ} (hef : HEORel (.base ⇒ .base) ef ef),
      ∃ e x : ℕ, ∀ k : ℕ, KTree heoBaseOracle (kStageInj heoBaseOracle) e (Nat.pair x k)
        (kleeneHEO.evalNat1 (Quotient.mk (heoSetoid _) ⟨ef, hef⟩) k) := fun {ef} hef ↦
    ⟨(KCode.comp .s9 (.pair (.const ef) .right)).encode, 0, fun k ↦
      KTree.comp (KTree.pair KTree.const KTree.right)
        (KTree.s9 (by rw [Nat.unpair_pair]; exact (kleeneHEO_evalNat1_iff hef k _).mp rfl))⟩
  exact kleeneHEO.ext_evalNat1 (congrFun (kStageInj_inj (hComp he₁) (hComp he₂) hEqVal'))

private theorem kRank_smn_lt {Fbase : (ℕ → ℕ) → ℕ} {c : KCode} {a x y : ℕ}
    (h : KEval Fbase (KCode.smn c a).encode x y) :
    kRank Fbase c.encode (Nat.pair a x) < kRank Fbase (KCode.smn c a).encode x := by
  have hc := kTree_iff_kEval.mp (KTree.smn.mp (kTree_iff_kEval.mpr h))
  have hp : KEval Fbase (KCode.pair (.const a) .id).encode x (Nat.pair a x) :=
    kTree_iff_kEval.mp (KTree.pair KTree.const KTree.id)
  change kRank Fbase c.encode (Nat.pair a x) <
    kRank Fbase (KCode.comp c (.pair (.const a) .id)).encode x
  rw [kRank_comp hp hc]; exact Order.lt_succ_of_le (le_max_right _ _)

private theorem not_kTree_divergeCode {Fbase : (ℕ → ℕ) → ℕ} (x y : ℕ) :
    ¬ KTree Fbase (kStageInj Fbase) (kleeneFixCode KCode.s9.encode).encode x y := by
  intro h
  let d := kleeneFixCode KCode.s9.encode
  let c₁ := KCode.smn kleeneRecUniv kleeneRecUniv.encode
  have hd : KEval Fbase d.encode x y := kTree_iff_kEval.mp h
  have h1 : kRank Fbase c₁.encode (Nat.pair KCode.s9.encode x) < kRank Fbase d.encode x := by
    have hd' : KEval Fbase (KCode.smn c₁ KCode.s9.encode).encode x y := hd
    exact kRank_smn_lt hd'
  have hc1 : KEval Fbase c₁.encode (Nat.pair KCode.s9.encode x) y := by
    have hd' : KEval Fbase (KCode.smn c₁ KCode.s9.encode).encode x y := hd
    exact kTree_iff_kEval.mp (KTree.smn.mp (kTree_iff_kEval.mpr hd'))
  have h2 : kRank Fbase kleeneRecUniv.encode
      (Nat.pair kleeneRecUniv.encode (Nat.pair KCode.s9.encode x)) <
      kRank Fbase c₁.encode (Nat.pair KCode.s9.encode x) := kRank_smn_lt hc1
  have hct : KTree Fbase (kStageInj Fbase) kleeneRecUniv.encode
      (Nat.pair kleeneRecUniv.encode (Nat.pair KCode.s9.encode x)) y :=
    KTree.smn.mp (kTree_iff_kEval.mpr hc1)
  rw [kleeneRecUniv_def] at hct
  obtain ⟨z, hz, hs⟩ := KTree.comp_iff.mp hct
  have hzeq : z = Nat.pair KCode.s9.encode (Nat.pair d.encode x) := by
    rw [kTree_primrecCode_iff] at hz
    simpa [d, kleeneFixCode_def, kleeneRecUniv_def, recStepEncode_def,
      KCode.decodeTotal_encode] using hz
  have hUniv : KEval Fbase KCode.s9.encode (Nat.pair KCode.s9.encode (Nat.pair d.encode x)) y :=
    kTree_iff_kEval.mp (hzeq ▸ hs)
  have h3 : kRank Fbase KCode.s9.encode (Nat.pair KCode.s9.encode (Nat.pair d.encode x)) <
      kRank Fbase kleeneRecUniv.encode
        (Nat.pair kleeneRecUniv.encode (Nat.pair KCode.s9.encode x)) := by
    rw [kleeneRecUniv_def, kRank_comp (kTree_iff_kEval.mp hz) (kTree_iff_kEval.mp hs), hzeq]
    exact Order.lt_succ_of_le (le_max_right _ _)
  have hs9a : KEval Fbase KCode.s9.encode (Nat.pair d.encode x) y :=
    kTree_iff_kEval.mp (by simpa using KTree.s9_iff.mp (kTree_iff_kEval.mpr hUniv))
  have h4 := kRank_s9 hs9a
  have h5 := kRank_s9 hd
  have hlt1 : kRank Fbase d.encode x < kRank Fbase KCode.s9.encode (Nat.pair d.encode x) := by
    rw [h5]; exact Order.lt_succ _
  have hlt2 : kRank Fbase KCode.s9.encode (Nat.pair d.encode x) <
      kRank Fbase KCode.s9.encode (Nat.pair KCode.s9.encode (Nat.pair d.encode x)) := by
    rw [h4]; exact Order.lt_succ _
  exact lt_irrefl _ (lt_trans hlt1 (lt_trans hlt2 (lt_trans h3 (lt_trans h2 h1))))

/-- `TypeStructure.kleeneHEO` models $\mathsf{QF\text{-}AC}^{0,1}$ via `gandySelectFor` and
`kGandySelect`. -/
theorem kleeneHEO_modelsQFAC01 : kleeneHEO.ModelsQFAC01 := by
  intro P htot
  refine Quotient.inductionOn P (fun ⟨eP, heP⟩ ↦ ?_) htot
  intro htot
  let Pq := Quotient.mk (heoSetoid (.base ⇒ (.base ⇒ .base) ⇒ .base)) ⟨eP, heP⟩
  let divergeCode : KCode := kleeneFixCode KCode.s9.encode
  let totChk : KCode := .comp (kExists2Shift .s9) (primrecCode p_snd_snd)
  let cPn : KCode := kCall (prPair (p_fst.comp p_fst) (p_snd_fst.comp p_fst))
  let cVal : KCode := kCall (prPair p_snd (p_snd_snd.comp (p_fst.comp p_fst)))
  let candCode : KCode := kLet totChk (kLet cPn (kIfZero cVal (.const 0) divergeCode))
  let selCode : KCode := gandySelectFor (KCode.smn candCode eP).encode
  have hCand_wit : ∀ (n : ℕ), ∃ e_wit : ℕ,
      KTree heoBaseOracle (kStageInj heoBaseOracle) selCode.encode n e_wit := fun n ↦ by
    obtain ⟨f, hf0⟩ := htot n
    refine Quotient.inductionOn f (fun ⟨ef, hef⟩ hf0 ↦ ?_) hf0
    obtain ⟨ePn, ePn', hPn, hPn', hePn⟩ := heP n n rfl
    have heqPn : ePn' = ePn := KTree.det hPn' hPn
    rw [heqPn] at hePn
    have hAppPn : kleeneHEO.app Pq (kleeneHEO.ofNat n) =
        Quotient.mk (heoSetoid _) ⟨ePn, hePn⟩ :=
      kleeneHEO_app_mk heP (rfl : HEORel .base n n) hePn hPn
    obtain ⟨v0, v0', hv0, hv0', hv0Rel⟩ := hePn ef ef hef
    have heqv0 : v0' = v0 := KTree.det hv0' hv0
    rw [heqv0] at hv0Rel
    have hVal0 : kleeneHEO.toNat
        (kleeneHEO.app (kleeneHEO.app Pq (kleeneHEO.ofNat n))
          (Quotient.mk (heoSetoid _) ⟨ef, hef⟩)) = v0 := by
      rw [hAppPn, kleeneHEO_app_mk hePn hef hv0Rel hv0, kleeneHEO_toNat_mk]
    have hv0_eq : v0 = (0 : ℕ) := by rw [← hVal0]; exact hf0
    subst hv0_eq
    have hTot : ∃ g : ℕ → ℕ, ∀ k,
        KTree heoBaseOracle (kStageInj heoBaseOracle) KCode.s9.encode (Nat.pair ef k) (g k) :=
      ⟨fun k ↦ kleeneHEO.evalNat1 (Quotient.mk (heoSetoid _) ⟨ef, hef⟩) k,
        fun k ↦ KTree.s9 ((kleeneHEO_evalNat1_iff hef k _).mp rfl)⟩
    obtain ⟨g, hg⟩ := hTot
    have hChk : KTree heoBaseOracle (kStageInj heoBaseOracle) totChk.encode
        (Nat.pair eP (Nat.pair n ef)) (kleeneExists2 g) :=
      KTree.comp_iff.mpr ⟨ef, by simp, kTree_kExists2Shift hasExists2Prefix_heoBaseOracle hg⟩
    have hCand0 : KTree heoBaseOracle (kStageInj heoBaseOracle)
        (KCode.smn candCode eP).encode (Nat.pair n ef) 0 :=
      (KTree.smn).mpr <| kTree_kLet_iff.mpr ⟨kleeneExists2 g, hChk,
        kTree_kLet_iff.mpr ⟨ePn, (kTree_kCall_iff _).mpr (by simpa using hPn),
          kTree_kIfZero_iff.mpr ⟨0, (kTree_kCall_iff _).mpr (by simpa using hv0),
            .inl ⟨rfl, KTree.const⟩⟩⟩⟩
    exact (kGandySelect hasExists2Prefix_heoBaseOracle _ n).mp ⟨ef, 0, hCand0⟩
  have hSelSound : ∀ (n e_wit : ℕ),
      KTree heoBaseOracle (kStageInj heoBaseOracle) selCode.encode n e_wit →
      ∃ he_wit : HEORel (.base ⇒ .base) e_wit e_wit,
        kleeneHEO.toNat (kleeneHEO.app (kleeneHEO.app Pq (kleeneHEO.ofNat n))
          (Quotient.mk (heoSetoid _) ⟨e_wit, he_wit⟩)) = 0 := by
    intro n e_wit hsel
    obtain ⟨v, hv⟩ := kGandySelect_sound hasExists2Prefix_heoBaseOracle hsel
    rw [KTree.smn] at hv
    obtain ⟨u, hu, hw⟩ := kTree_kLet_iff.mp hv
    obtain ⟨z, hz, hu'⟩ := KTree.comp_iff.mp hu
    simp only [kTree_primrecCode_iff, Nat.unpair_pair] at hz
    rw [hz] at hu'
    obtain ⟨g, hg, _⟩ := kTree_kExists2Shift_inv hasExists2Prefix_heoBaseOracle hu'
    have he_wit : HEORel (.base ⇒ .base) e_wit e_wit := fun k₁ k₂ hk ↦
      hk ▸ ⟨g k₁, g k₁, by simpa using KTree.s9_iff.mp (hg k₁),
        by simpa using KTree.s9_iff.mp (hg k₁), rfl⟩
    obtain ⟨ePn', hPn', hIf⟩ := kTree_kLet_iff.mp hw
    obtain ⟨ePn, ePn'', hPn, hPn'', hePn⟩ := heP n n rfl
    have heqPn'' : ePn'' = ePn := KTree.det hPn'' hPn
    rw [heqPn''] at hePn
    have hPn'_kt := (kTree_kCall_iff _).mp hPn'
    simp only [Nat.unpair_pair] at hPn'_kt
    have heqPn : ePn' = ePn := KTree.det hPn'_kt hPn
    rw [heqPn] at hIf
    obtain ⟨b, hb, (⟨rfl, _⟩ | ⟨_, hdiv⟩)⟩ := kTree_kIfZero_iff.mp hIf
    · have hv_kt := (kTree_kCall_iff _).mp hb
      simp only [Nat.unpair_pair] at hv_kt
      refine ⟨he_wit, ?_⟩
      change kleeneHEO.toNat (kleeneHEO.app (kleeneHEO.app
          (Quotient.mk (heoSetoid _) ⟨eP, heP⟩) (Quotient.mk (heoSetoid .base) ⟨n, rfl⟩))
          (Quotient.mk (heoSetoid _) ⟨e_wit, he_wit⟩)) = (0 : ℕ)
      rw [kleeneHEO_app_mk heP (rfl : HEORel .base n n) hePn hPn,
        kleeneHEO_app_mk hePn he_wit (rfl : HEORel .base 0 0) hv_kt]; rfl
    · exact absurd hdiv (not_kTree_divergeCode _ _)
  have hSelRel : HEORel (.base ⇒ .base ⇒ .base) selCode.encode selCode.encode := by
    intro n₁ n₂ hn; subst hn
    obtain ⟨e_wit, hsel⟩ := hCand_wit n₁
    obtain ⟨he_wit, _⟩ := hSelSound n₁ e_wit hsel
    exact ⟨e_wit, e_wit, hsel, hsel, he_wit⟩
  refine ⟨Quotient.mk (heoSetoid _) ⟨selCode.encode, hSelRel⟩, fun (n : ℕ) ↦ ?_⟩
  obtain ⟨e_wit, hsel⟩ := hCand_wit n
  obtain ⟨he_wit, h0⟩ := hSelSound n e_wit hsel
  change kleeneHEO.toNat (kleeneHEO.app (kleeneHEO.app Pq (kleeneHEO.ofNat n))
      (kleeneHEO.app (Quotient.mk (heoSetoid _) ⟨selCode.encode, hSelRel⟩)
        (Quotient.mk (heoSetoid .base) ⟨n, rfl⟩))) = (0 : ℕ)
  rw [kleeneHEO_app_mk hSelRel (rfl : HEORel .base n n) he_wit hsel]
  exact h0

/-- `TypeStructure.kleeneHEO` models $\mathsf{RCA}_0^\omega$. -/
theorem kleeneHEO_isRCA0Omega : kleeneHEO.IsRCA0Omega :=
  ⟨kleeneHEO_hasCombinators, kleeneHEO_hasArithOps, kleeneHEO_modelsQFIA,
    kleeneHEO_modelsQFAC10, modelsISigma_nat 1 _⟩

end HigherOrderPrinciples

section FullComprehension

private theorem primrec_list_getD : ∀ L : List ℕ, Primrec (fun i : ℕ ↦ L.getD i 0)
  | [] => (Primrec.const 0).of_eq fun _ ↦ rfl
  | a :: L' =>
    (Primrec.ite (Primrec.eq.comp Primrec.id (.const 0)) (.const a)
      ((primrec_list_getD L').comp (Primrec.nat_sub.comp Primrec.id (.const 1)))).of_eq
      fun i ↦ by cases i <;> simp

private theorem kleeneHEO_skolem_choose {m k : ℕ} (ψ : L2FullFormula m (k + 1))
    (v : Fin m → ℕ) (S : Fin k → Set ℕ) (hS : ∀ j, S j ∈ kleeneHEO.omegaModel)
    (hWit : ∃ X : Set ℕ, ψ.Holds Set.univ v (Fin.snoc S X)) :
    Classical.choose hWit ∈ kleeneHEO.omegaModel := by
  classical
  choose χ hχ using fun j : Fin k ↦ kleeneHEO.mem_omegaModel_iff.mp (hS j)
  let eOf : Fin k → {e : ℕ // HEORel (.base ⇒ .base) e e} := fun j ↦ (χ j).out
  have hχ_eq (j : Fin k) : Quotient.mk (heoSetoid (.base ⇒ .base)) (eOf j) = χ j :=
    Quotient.out_eq (χ j)
  let L : List ℕ := List.ofFn (fun j : Fin k ↦ (eOf j).val)
  have hL (j : Fin k) : L.getD j.val 0 = (eOf j).val := by
    simp [L, List.getD_eq_getElem?_getD, j.isLt]
  let cFml : ℕ := encodeTypedFull ⟨m, k, ψ⟩
  let cVec : ℕ := encodeNatVec v
  let fConst : ℕ → ℕ := fun p ↦
    let u := p.unpair.2
    if u = 0 then 1 else if u = 1 then cFml else if u = 2 then cVec
    else if u = 3 then p.unpair.1 else 0
  have hfConst : Primrec fConst := by
    have hx := Primrec.fst.comp Primrec.unpair
    have hu := Primrec.snd.comp Primrec.unpair
    exact Primrec.ite (Primrec.eq.comp hu (.const 0)) (.const 1) <|
      Primrec.ite (Primrec.eq.comp hu (.const 1)) (.const cFml) <|
        Primrec.ite (Primrec.eq.comp hu (.const 2)) (.const cVec) <|
          Primrec.ite (Primrec.eq.comp hu (.const 3)) hx (.const 0)
  let cConst : KCode := primrecCode hfConst
  let fLookup : ℕ → ℕ := fun p ↦
    let w := p.unpair.2 - 4
    Nat.pair (L.getD w.unpair.1 0) w.unpair.2
  have hfLookup : Primrec fLookup := by
    have hw := Primrec.nat_sub.comp (Primrec.snd.comp Primrec.unpair) (.const 4)
    exact Primrec₂.natPair.comp
      ((primrec_list_getD L).comp (Primrec.fst.comp (Primrec.unpair.comp hw)))
      (Primrec.snd.comp (Primrec.unpair.comp hw))
  let cLookup : KCode := kCall hfLookup
  have hSel : Primrec (fun p : ℕ ↦
      (if 4 ≤ p.unpair.2 ∧ (p.unpair.2 - 4).unpair.1 < k then cLookup else cConst).encode) := by
    have hu := Primrec.snd.comp Primrec.unpair
    have hw := Primrec.nat_sub.comp hu (.const 4)
    have hp := (Primrec.nat_le.comp (.const 4) hu).and
      (Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.unpair.comp hw)) (.const k))
    exact (Primrec.ite hp (.const cLookup.encode) (.const cConst.encode)).of_eq fun p ↦ by
      split_ifs <;> rfl
  let body : KCode := kDispatch
    (fun p ↦ if 4 ≤ p.unpair.2 ∧ (p.unpair.2 - 4).unpair.1 < k then cLookup else cConst) hSel
  let skCode : KCode := .s8Base body
  have hgFor (x : ℕ) : ∃ g : ℕ → ℕ,
      (∀ u : ℕ, KTree heoBaseOracle (kStageInj heoBaseOracle) body.encode (Nat.pair x u) (g u)) ∧
      g 0 = 1 ∧ g 1 = cFml ∧ g 2 = cVec ∧ g 3 = x ∧
      ∀ (j : Fin k) (y : ℕ), g (Nat.pair j.val y + 4) = 1 ↔ y ∈ S j := by
    let g : ℕ → ℕ := fun u ↦
      if u < 4 then fConst (Nat.pair x u) else
        let w := u - 4
        if hw : w.unpair.1 < k then
          kleeneHEO.evalNat1 (χ ⟨w.unpair.1, hw⟩) w.unpair.2
        else 0
    refine ⟨g, fun u ↦ ?_, by simp [g, fConst], by simp [g, fConst], by simp [g, fConst],
      by simp [g, fConst], fun j y ↦ ?_⟩
    · refine (kTree_kDispatch_iff hSel).mpr ?_
      by_cases hu4 : 4 ≤ u
      · by_cases hwk : (u - 4).unpair.1 < k
        · have hbr : (if 4 ≤ (Nat.pair x u).unpair.2 ∧ ((Nat.pair x u).unpair.2 - 4).unpair.1 < k
              then cLookup else cConst) = cLookup := by simp [hu4, hwk]
          rw [hbr]; dsimp only [cLookup]; refine (kTree_kCall_iff hfLookup).mpr ?_
          have hg_val : g u =
              kleeneHEO.evalNat1 (χ ⟨(u - 4).unpair.1, hwk⟩) (u - 4).unpair.2 := by
            simp [g, show ¬ u < 4 by omega, hwk]; rfl
          rw [hg_val]; simp only [fLookup, Nat.unpair_pair, hL ⟨(u - 4).unpair.1, hwk⟩]
          rw [← hχ_eq ⟨(u - 4).unpair.1, hwk⟩]
          exact (kleeneHEO_evalNat1_iff (eOf ⟨(u - 4).unpair.1, hwk⟩).property _ _).mp rfl
        · have hbr : (if 4 ≤ (Nat.pair x u).unpair.2 ∧ ((Nat.pair x u).unpair.2 - 4).unpair.1 < k
              then cLookup else cConst) = cConst := by simp [hu4, hwk]
          rw [hbr]
          have hg_val : g u = 0 := by simp [g, show ¬ u < 4 by omega, hwk]
          have hf_val : fConst (Nat.pair x u) = 0 := by
            simp [fConst, show u ≠ 0 by omega, show u ≠ 1 by omega, show u ≠ 2 by omega,
              show u ≠ 3 by omega]
          rw [hg_val, ← hf_val]; exact kTree_primrecCode hfConst _
      · have hbr : (if 4 ≤ (Nat.pair x u).unpair.2 ∧ ((Nat.pair x u).unpair.2 - 4).unpair.1 < k
            then cLookup else cConst) = cConst := by simp [hu4]
        rw [hbr]
        have hg_val : g u = fConst (Nat.pair x u) := by simp [g, show u < 4 by omega]
        rw [hg_val]; exact kTree_primrecCode hfConst _
    · have hnot : ¬ Nat.pair j.val y + 4 < 4 := by omega
      simp only [g, hnot, ↓reduceIte, Nat.add_sub_cancel, Nat.unpair_pair, j.isLt, ↓reduceDIte,
        Fin.eta]
      exact (hχ j y).symm
  have hSkVal (x : ℕ) : KTree heoBaseOracle (kStageInj heoBaseOracle) skCode.encode x
      (if x ∈ Classical.choose hWit then 1 else 0) := by
    obtain ⟨g, hg, hg0, hg1, hg2, hg3, hg4⟩ := hgFor x
    have hsk_pair := heoBaseOracle_skolem ψ v S hWit (by omega) hg1 hg2 hg4
    rw [hg3] at hsk_pair
    have hsk : heoBaseOracle g = if x ∈ Classical.choose hWit then 1 else 0 := by
      split_ifs with hx
      · exact hsk_pair.1 hx
      · exact hsk_pair.2 hx
    exact hsk ▸ KTree.s8Base hg
  have hSkRel : HEORel (.base ⇒ .base) skCode.encode skCode.encode := fun x₁ x₂ hx ↦
    hx ▸ ⟨_, _, hSkVal x₁, hSkVal x₁, rfl⟩
  refine kleeneHEO.mem_omegaModel_iff.mpr ⟨Quotient.mk (heoSetoid _) ⟨skCode.encode, hSkRel⟩,
    fun (x : ℕ) ↦ ?_⟩
  have hEv : kleeneHEO.evalNat1 (Quotient.mk (heoSetoid _) ⟨skCode.encode, hSkRel⟩) x =
      (if x ∈ Classical.choose hWit then (1 : ℕ) else 0) :=
    (kleeneHEO_evalNat1_iff hSkRel x _).mpr (hSkVal x)
  change x ∈ Classical.choose hWit ↔
    kleeneHEO.evalNat1 (Quotient.mk (heoSetoid _) ⟨skCode.encode, hSkRel⟩) x = (1 : ℕ)
  rw [hEv]
  by_cases hx : x ∈ Classical.choose hWit
  · exact ⟨fun _ ↦ by simp [hx], fun _ ↦ hx⟩
  · exact ⟨fun h ↦ absurd h hx, fun h ↦ by simp [hx] at h⟩

/-- Tarski--Vaught theorem: satisfaction of every `L2FullFormula` in `(ℕ, kleeneHEO.omegaModel)`
coincides with satisfaction in `(ℕ, Set.univ)`. -/
theorem kleeneHEO_tarskiVaught :
    ∀ {m k : ℕ} (φ : L2FullFormula m k) (v : Fin m → ℕ) (S : Fin k → Set ℕ),
      (∀ j, S j ∈ kleeneHEO.omegaModel) →
      (φ.Holds kleeneHEO.omegaModel v S ↔ φ.Holds Set.univ v S)
  | _, _, .falsum, _, _, _ => Iff.rfl
  | _, _, .eq _ _, _, _, _ => Iff.rfl
  | _, _, .le _ _, _, _, _ => Iff.rfl
  | _, _, .mem _ _, _, _, _ => Iff.rfl
  | _, _, .imp φ ψ, v, S, hS =>
    imp_congr (kleeneHEO_tarskiVaught φ v S hS) (kleeneHEO_tarskiVaught ψ v S hS)
  | _, _, .all φ, v, S, hS =>
    forall_congr' fun x ↦ kleeneHEO_tarskiVaught φ (Fin.snoc v x) S hS
  | _, _, .allSet φ, v, S, hS => by
    constructor
    · intro hAll X _
      by_contra hnot
      have hWit : ∃ X' : Set ℕ, φ.not.Holds Set.univ v (Fin.snoc S X') := ⟨X, hnot⟩
      have hX₀ : Classical.choose hWit ∈ kleeneHEO.omegaModel :=
        kleeneHEO_skolem_choose φ.not v S hS hWit
      have hHold : φ.not.Holds Set.univ v (Fin.snoc S (Classical.choose hWit)) :=
        Classical.choose_spec hWit
      have hS' : ∀ j : Fin (_ + 1),
          (Fin.snoc S (Classical.choose hWit) : Fin (_ + 1) → Set ℕ) j ∈
            kleeneHEO.omegaModel := fun j ↦ by
        cases j using Fin.lastCases with
        | last => rw [Fin.snoc_last]; exact hX₀
        | cast i => rw [Fin.snoc_castSucc]; exact hS i
      exact hHold ((kleeneHEO_tarskiVaught φ v _ hS').mp (hAll _ hX₀))
    · intro hAll (X : Set ℕ) hX
      have hS' : ∀ j : Fin (_ + 1),
          (Fin.snoc S X : Fin (_ + 1) → Set ℕ) j ∈ kleeneHEO.omegaModel := fun j ↦ by
        cases j using Fin.lastCases with
        | last => rw [Fin.snoc_last (α := fun _ ↦ Set ℕ)]; exact hX
        | cast i => rw [Fin.snoc_castSucc (α := fun _ ↦ Set ℕ)]; exact hS i
      exact (kleeneHEO_tarskiVaught φ v _ hS').mpr (hAll X (Set.mem_univ X))

/-- `(ℕ, kleeneHEO.omegaModel)` satisfies full second-order arithmetic $\mathsf{Z}_2$. -/
theorem kleeneHEO_modelsZ2 : ModelsZ2 ℕ kleeneHEO.omegaModel := by
  refine ⟨kleeneHEO_isRCA0Omega.modelsRCA0, fun {m k} φ v S hS ↦ ?_⟩
  let ψ : L2FullFormula m (k + 1) :=
    .all (.iff (.mem (Fin.last k) (.var (Fin.last m))) (mapFullParams Fin.castSucc φ))
  have hWit : ∃ X : Set ℕ, ψ.Holds Set.univ v (Fin.snoc S X) := by
    refine ⟨{x : ℕ | φ.Holds Set.univ (Fin.snoc v x) S}, fun x ↦ ?_⟩
    simp only [L2FullFormula.holds_iff, L2FullFormula.holds_mem, L2Term.eval_var,
      Fin.snoc_last, holds_mapFullParams]
    have hcomp : Fin.snoc S {x : ℕ | φ.Holds Set.univ (Fin.snoc v x) S} ∘ Fin.castSucc = S := by
      ext j; simp
    rw [hcomp]; rfl
  have hMem : Classical.choose hWit ∈ kleeneHEO.omegaModel :=
    kleeneHEO_skolem_choose ψ v S hS hWit
  have hSpec := Classical.choose_spec hWit
  have hSetEq : {x : ℕ | φ.Holds kleeneHEO.omegaModel (Fin.snoc v x) S} =
      Classical.choose hWit := by
    ext x
    have hx := hSpec x
    simp only [L2FullFormula.holds_iff, L2FullFormula.holds_mem, L2Term.eval_var,
      Fin.snoc_last, holds_mapFullParams] at hx
    have hcomp : Fin.snoc S (Classical.choose hWit) ∘ Fin.castSucc = S := by ext j; simp
    rw [hcomp] at hx
    exact (kleeneHEO_tarskiVaught φ (Fin.snoc v x) S hS).trans hx.symm
  exact hSetEq.symm ▸ hMem

/-- `TypeStructure.kleeneHEO` models $\mathsf{ACA}_0^\omega$. -/
theorem kleeneHEO_isACA0Omega : kleeneHEO.IsACA0Omega :=
  ⟨kleeneHEO_isRCA0Omega, kleeneHEO_modelsExists2, kleeneHEO_modelsZ2.modelsACA0⟩

/-- `TypeStructure.kleeneHEO` models $\mathsf{Z}_2^\omega$. -/
theorem kleeneHEO_isZ2Omega : kleeneHEO.IsZ2Omega :=
  ⟨kleeneHEO_isACA0Omega, kleeneHEO_modelsZ2⟩

/-- Normann--Sanders model-existence theorem under standard Lean axioms: `kleeneHEO` witnesses
that $\mathsf{Z}_2^\omega + \mathsf{QF\text{-}AC}^{0,1} + \mathsf{C}_{\mathrm{inj}}$ is
satisfiable in `TypeStructure`. -/
theorem normannSanders_z2Omega_models_qfac01_cInj_proved :
    ∃ M : TypeStructure, M.IsZ2Omega ∧ M.ModelsQFAC01 ∧ M.ModelsCInj :=
  ⟨kleeneHEO, kleeneHEO_isZ2Omega, kleeneHEO_modelsQFAC01, kleeneHEO_modelsCInj⟩

end FullComprehension

end TypeStructure
