module

public import PaperLib.Algebra.Universal.Modularity.Basic

/-!
# Day Shifting Terms, Jónsson Terms, Maltsev Theorems, and Separation Models

This module builds on `PaperLib.Algebra.Universal.Modularity.Basic` to establish the classic
Maltsev characterizations of congruence-modular and congruence-distributive varieties together with
the commutator–meet identity and separating models:

- **Day shifting terms and Day's Maltsev theorem**: `IsDayTermSeqOn`, `IsDayTermSeq`, Day's
  Shifting Lemma (`IsDayTermSeqOn.shiftRel`), congruence modularity from Day terms
  (`IsDayTermSeqOn.isCongruenceModular`), and Day's equivalence
  `isCongruenceModularClass_classHSP_iff` / `IsEquationalVariety.isCongruenceModularClass_iff`.
- **Jónsson terms, Jónsson's Maltsev theorem, and commutator–meet identity**:
  `IsJonssonTermSeqOn`, `IsJonssonTermSeq`, polynomial term substitution (`IsPolyOp.realize_term`),
  congruence distributivity from Jónsson terms (`IsJonssonTermSeqOn.isCongruenceDistributive`),
  Jónsson's equivalence `isCongruenceDistributiveClass_classHSP_iff` /
  `IsEquationalVariety.isCongruenceDistributiveClass_iff`, and the commutator–meet theorem
  `IsJonssonTermSeqOn.commutator_eq_inf` / `commutator_eq_inf_of_isCongruenceDistributiveClass`.
- **Three-way modular and distributive separation models**: distributive lattice model `BoolLat`
  over `latLanguage`, modular non-distributive `BoolXor × BoolXor`, and non-modular `Fin 4` over
  `Language.empty`.

## Main declarations

- `FirstOrder.Language.IsDayTermSeqOn`, `FirstOrder.Language.IsDayTermSeq`,
  `FirstOrder.Language.IsDayTermSeqOn.shiftRel`,
  `FirstOrder.Language.IsDayTermSeqOn.isCongruenceModular`,
  `FirstOrder.Language.isCongruenceModularClass_classHSP_iff`,
  `FirstOrder.Language.IsEquationalVariety.isCongruenceModularClass_iff`.
- `FirstOrder.Language.IsJonssonTermSeqOn`, `FirstOrder.Language.IsJonssonTermSeq`,
  `FirstOrder.Language.IsPolyOp.realize_term`,
  `FirstOrder.Language.IsJonssonTermSeqOn.isCongruenceDistributive`,
  `FirstOrder.Language.isCongruenceDistributiveClass_classHSP_iff`,
  `FirstOrder.Language.IsEquationalVariety.isCongruenceDistributiveClass_iff`,
  `FirstOrder.Language.IsJonssonTermSeqOn.commutator_eq_inf`,
  `FirstOrder.Language.commutator_eq_inf_of_isCongruenceDistributiveClass`.
- `FirstOrder.Language.latLanguage`, `FirstOrder.Language.BoolLat`,
  `FirstOrder.Language.boolLatJonssonTerms`,
  `FirstOrder.Language.isCongruenceDistributiveClass_classHSP_boolLat`,
  `FirstOrder.Language.boolXorDayTerms`,
  `FirstOrder.Language.isCongruenceModularClass_classHSP_boolXor`,
  `FirstOrder.Language.not_isCongruenceDistributive_boolXor_prod`,
  `FirstOrder.Language.not_isJonssonTermSeq_boolXor`,
  `FirstOrder.Language.not_isCongruenceModular_empty_fin4`,
  `FirstOrder.Language.not_isDayTermSeqOn_empty_fin4`.
-/

@[expose] public section

universe u v w w'

open CategoryTheory (Bundled)
open PaperLib (IsDistribLattice)

namespace FirstOrder.Language

/-! ### Alternating Chain Extraction and Free-Algebra Relabeling Helpers -/

section FreeAlgebraHelpers
private lemma exists_fin_seq_of_altChain {X : Type*} {R S : X → X → Prop} :
    ∀ {n : ℕ} {x y : X}, Congruence.AltChain R S n x y →
      ∃ q : Fin (n + 1) → X, q 0 = x ∧ q (Fin.last n) = y ∧
        (∀ i : Fin n, Even i.val → R (q i.castSucc) (q i.succ)) ∧
        (∀ i : Fin n, Odd i.val → S (q i.castSucc) (q i.succ))
  | 0, _, _, hxy => ⟨fun _ ↦ _, rfl, hxy, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  | n + 1, _, y, ⟨z, hxz, hzy⟩ => by
    obtain ⟨q₀, hq0, hqn, hqe, hqo⟩ := exists_fin_seq_of_altChain hxz
    let q : Fin (n + 2) → X := fun k ↦ if hk : k.val < n + 1 then q₀ ⟨k.val, hk⟩ else y
    have hstep : ∀ i : Fin (n + 1), if Even i.val then R (q i.castSucc) (q i.succ)
        else S (q i.castSucc) (q i.succ) := fun i ↦ by
      rw [show q i.castSucc = q₀ i by simp only [q, Fin.val_castSucc, i.isLt, ↓reduceDIte] ]
      by_cases hlt : i.val < n
      · rw [show q i.succ = q₀ (⟨i.val, hlt⟩ : Fin n).succ by
          simp only [q, Fin.val_succ, Nat.succ_lt_succ hlt, ↓reduceDIte]; rfl]
        split_ifs with he; exacts [hqe ⟨i.val, hlt⟩ he, hqo ⟨i.val, hlt⟩
            (Nat.not_even_iff_odd.mp he)]
      · rw [show i = Fin.last n from Fin.ext (Nat.eq_of_lt_succ_of_not_lt i.isLt hlt), hqn,
          show q (Fin.last n).succ = y by simp [q] ]
        simpa only [Fin.val_last] using hzy
    refine ⟨q, by simp [q, hq0], by simp [q],
      fun i hi ↦ by simpa only [hi, ↓reduceIte] using hstep i, fun i hi ↦ ?_⟩
    simpa only [Nat.not_even_iff_odd.mpr hi, ↓reduceIte] using hstep i

private def finFreeHom {L : Language.{u, v}}
    (K : Set (Bundled.{max u w} L.Structure)) {k : ℕ} (r : ℕ) (τ : Fin k → Fin r) :
    FreeAlgebra K (ULift.{max u w} (Fin k)) →[L] FreeAlgebra K (ULift.{max u w} (Fin r)) :=
  FreeAlgebra.lift (fun _ _ ht ↦ FreeAlgebra.satisfiesEquation_of_equationalCongruence _ ht)
    (FreeAlgebra.iot K _ ∘ fun i ↦ ULift.up (τ i.down))

private lemma satisfiesEquation_of_quotMk_eq {L : Language.{u, v}}
    {K : Set (Bundled.{max u w} L.Structure)} {k : ℕ} {s₁ s₂ : L.Term (ULift.{max u w} (Fin k))}
    {A : Bundled.{max u w} L.Structure} (hA : A ∈ K)
    (h : FreeAlgebra.quotMk K (ULift.{max u w} (Fin k)) s₁ =
      FreeAlgebra.quotMk K (ULift.{max u w} (Fin k)) s₂) :
    SatisfiesEquation A (s₁.relabel ULift.down) (s₂.relabel ULift.down) :=
  satisfiesEquation_iff.mpr fun ν ↦ by
    simpa only [Term.realize_relabel] using FreeAlgebra.quotMk_eq_iff.mp h A hA (ν ∘ ULift.down)

private lemma satisfiesEquation_relabel_of_ker {L : Language.{u, v}}
    {K : Set (Bundled.{max u w} L.Structure)} {k r : ℕ} (τ : Fin k → Fin r)
    {s₁ s₂ : L.Term (ULift.{max u w} (Fin k))} {A : Bundled.{max u w} L.Structure} (hA : A ∈ K)
    (h : Congruence.ker (finFreeHom K r τ)
      (FreeAlgebra.quotMk K _ s₁) (FreeAlgebra.quotMk K _ s₂)) :
    SatisfiesEquation A ((s₁.relabel ULift.down).relabel τ)
      ((s₂.relabel ULift.down).relabel τ) := by
  rw [Congruence.ker_rel, finFreeHom, FreeAlgebra.lift_quotMk, FreeAlgebra.lift_quotMk,
    ← Term.realize_relabel, ← Term.realize_relabel, FreeAlgebra.realize_iot,
    FreeAlgebra.realize_iot] at h
  exact satisfiesEquation_iff.mpr fun ν ↦ by
    simpa only [Term.realize_relabel, Function.comp_def] using
      FreeAlgebra.quotMk_eq_iff.mp h A hA (ν ∘ ULift.down)

private lemma forall_finEqs_classHSP {L : Language.{u, v}} {E : Set L.FinEquation}
    {K : Set (Bundled.{w} L.Structure)} (hK : ∀ A ∈ K, ∀ e ∈ E, SatisfiesEquation A e.2.1 e.2.2)
    {B : Bundled.{w} L.Structure} (hB : B ∈ classHSP K) :
    ∀ e ∈ E, SatisfiesEquation B e.2.1 e.2.2 := fun e he ↦
  mem_modelsFinEquations_iff.mp (classHSP_subset_modelsFinEquations_finEquationalTheory K hB)
    e (mem_finEquationalTheory_iff.mpr fun A hA ↦ hK A hA e he)
end FreeAlgebraHelpers

/-! ### Day Shifting Terms and Day's Maltsev Theorem -/

section DayTerms
/-- `m : Fin (n + 1) → L.Term (Fin 4)` forms *Day shifting terms* of length `n` on `M`. -/
def IsDayTermSeqOn (L : Language.{u, v}) (M : Type w) [L.Structure M] {n : ℕ}
    (m : Fin (n + 1) → L.Term (Fin 4)) : Prop :=
  (∀ x y z w : M, (m 0).realize ![x, y, z, w] = x) ∧
  (∀ x y z w : M, (m (Fin.last n)).realize ![x, y, z, w] = w) ∧
  (∀ (i : Fin (n + 1)) (x y : M), (m i).realize ![x, y, y, x] = x) ∧
  (∀ (i : Fin n), Even i.val → ∀ x w : M,
    (m i.castSucc).realize ![x, x, w, w] = (m i.succ).realize ![x, x, w, w]) ∧
  (∀ (i : Fin n), Odd i.val → ∀ x y w : M,
    (m i.castSucc).realize ![x, y, y, w] = (m i.succ).realize ![x, y, y, w])

/-- Definitional unfolding of `IsDayTermSeqOn L M m`. -/
theorem isDayTermSeqOn_def (L : Language.{u, v}) (M : Type w) [L.Structure M] {n : ℕ}
    (m : Fin (n + 1) → L.Term (Fin 4)) : IsDayTermSeqOn L M m =
      ((∀ x y z w : M, (m 0).realize ![x, y, z, w] = x) ∧
       (∀ x y z w : M, (m (Fin.last n)).realize ![x, y, z, w] = w) ∧
       (∀ (i : Fin (n + 1)) (x y : M), (m i).realize ![x, y, y, x] = x) ∧
       (∀ (i : Fin n), Even i.val → ∀ x w : M,
         (m i.castSucc).realize ![x, x, w, w] = (m i.succ).realize ![x, x, w, w]) ∧
       (∀ (i : Fin n), Odd i.val → ∀ x y w : M,
         (m i.castSucc).realize ![x, y, y, w] = (m i.succ).realize ![x, y, y, w])) := rfl

/-- Equational characterization of a Day shifting term sequence `IsDayTermSeqOn L M m`. -/
@[grind =] theorem isDayTermSeqOn_iff {L : Language.{u, v}} {M : Type w} [L.Structure M] {n : ℕ}
    {m : Fin (n + 1) → L.Term (Fin 4)} : IsDayTermSeqOn L M m ↔
      (∀ x y z w : M, (m 0).realize ![x, y, z, w] = x) ∧
      (∀ x y z w : M, (m (Fin.last n)).realize ![x, y, z, w] = w) ∧
      (∀ (i : Fin (n + 1)) (x y : M), (m i).realize ![x, y, y, x] = x) ∧
      (∀ (i : Fin n), Even i.val → ∀ x w : M,
        (m i.castSucc).realize ![x, x, w, w] = (m i.succ).realize ![x, x, w, w]) ∧
      (∀ (i : Fin n), Odd i.val → ∀ x y w : M,
        (m i.castSucc).realize ![x, y, y, w] = (m i.succ).realize ![x, y, y, w]) := Iff.rfl

/-- `m` is a *Day term sequence* across `K` if `IsDayTermSeqOn L A m` holds for every `A ∈ K`. -/
def IsDayTermSeq {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) {n : ℕ}
    (m : Fin (n + 1) → L.Term (Fin 4)) : Prop := ∀ A ∈ K, IsDayTermSeqOn L A m

/-- Definitional unfolding of `IsDayTermSeq K m`. -/
theorem isDayTermSeq_def {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) {n : ℕ}
    (m : Fin (n + 1) → L.Term (Fin 4)) : IsDayTermSeq K m = ∀ A ∈ K, IsDayTermSeqOn L A m := rfl

/-- Pointwise characterization of `IsDayTermSeq K m` across members `A ∈ K`. -/
@[simp, grind =] theorem isDayTermSeq_iff {L : Language.{u, v}} {K : Set (Bundled.{w} L.Structure)}
    {n : ℕ} {m : Fin (n + 1) → L.Term (Fin 4)} :
    IsDayTermSeq K m ↔ ∀ A ∈ K, IsDayTermSeqOn L A m := Iff.rfl

private def dayFinEqs {L : Language.{u, v}} {n : ℕ}
    (m : Fin (n + 1) → L.Term (Fin 4)) : Set L.FinEquation :=
  {⟨4, m 0, Term.var 0⟩, ⟨4, m (Fin.last n), Term.var 3⟩} ∪
  Set.range (fun i : Fin (n + 1) ↦ (⟨2, (m i).relabel ![0, 1, 1, 0], Term.var 0⟩ : L.FinEquation)) ∪
  {e | ∃ (i : Fin n) (_ : Even i.val),
    e = ⟨2, (m i.castSucc).relabel ![0, 0, 1, 1], (m i.succ).relabel ![0, 0, 1, 1]⟩} ∪
  {e | ∃ (i : Fin n) (_ : Odd i.val),
    e = ⟨3, (m i.castSucc).relabel ![0, 1, 1, 2], (m i.succ).relabel ![0, 1, 1, 2]⟩}

private lemma isDayTermSeqOn_iff_dayFinEqs {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} {m : Fin (n + 1) → L.Term (Fin 4)} :
    IsDayTermSeqOn L M m ↔ ∀ e ∈ dayFinEqs m, SatisfiesEquation M e.2.1 e.2.2 := by
  have ht4 : ∀ v : Fin 4 → M, ![v 0, v 1, v 2, v 3] = v := fun v ↦ funext fun j ↦ by
    fin_cases j <;> rfl
  refine ⟨fun ⟨h1, h2, h3, h4, h5⟩ e he ↦ ?_, fun h ↦
    ⟨fun x y z w ↦ satisfiesEquation_iff.mp (h _ (.inl (.inl (.inl (.inl rfl))))) ![x, y, z, w],
     fun x y z w ↦ satisfiesEquation_iff.mp (h _ (.inl (.inl (.inl (.inr rfl))))) ![x, y, z, w],
     fun i x y ↦ by
       have h₀ := satisfiesEquation_iff.mp (h _ (.inl (.inl (.inr ⟨i, rfl⟩)))) ![x, y]
       rwa [Term.realize_relabel, Term.realize_var, ← ht4 (_ ∘ _)] at h₀,
     fun i hi x w ↦ by
       have h₀ := satisfiesEquation_iff.mp (h _ (.inl (.inr ⟨i, hi, rfl⟩))) ![x, w]
       rwa [Term.realize_relabel, Term.realize_relabel, ← ht4 (_ ∘ _)] at h₀,
     fun i hi x y w ↦ by
       have h₀ := satisfiesEquation_iff.mp (h _ (.inr ⟨i, hi, rfl⟩)) ![x, y, w]
       rwa [Term.realize_relabel, Term.realize_relabel, ← ht4 (_ ∘ _)] at h₀⟩⟩
  rcases he with (((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
  · exact satisfiesEquation_iff.mpr fun v ↦ ht4 v ▸ h1 _ _ _ _
  · exact satisfiesEquation_iff.mpr fun v ↦ ht4 v ▸ h2 _ _ _ _
  · exact satisfiesEquation_iff.mpr fun u ↦ by
      rw [Term.realize_relabel, Term.realize_var, ← ht4 (_ ∘ _)]; exact h3 i _ _
  · exact satisfiesEquation_iff.mpr fun u ↦ by
      rw [Term.realize_relabel, Term.realize_relabel, ← ht4 (_ ∘ _)]; exact h4 i hi _ _
  · exact satisfiesEquation_iff.mpr fun u ↦ by
      rw [Term.realize_relabel, Term.realize_relabel, ← ht4 (_ ∘ _)]; exact h5 i hi _ _ _

namespace IsDayTermSeqOn
/-- Indexed direct products preserve `IsDayTermSeqOn` coordinatewise. -/
theorem pi {L : Language.{u, v}} {ι : Type*} {M : ι → Type w} [∀ i, L.Structure (M i)]
    {n : ℕ} {m : Fin (n + 1) → L.Term (Fin 4)}
    (h : ∀ j, IsDayTermSeqOn L (M j) m) : IsDayTermSeqOn L (∀ j, M j) m :=
  isDayTermSeqOn_iff_dayFinEqs.mpr fun e he ↦
    SatisfiesEquation.pi fun j ↦ isDayTermSeqOn_iff_dayFinEqs.mp (h j) e he
variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {n : ℕ}
  {m : Fin (n + 1) → L.Term (Fin 4)}
/-- Day boundary law (D1, left endpoint): `(m 0).realize ![x, y, z, w] = x`. -/
theorem zero_realize (hm : IsDayTermSeqOn L M m) (x y z w : M) : (m 0).realize ![x, y, z, w] = x :=
  hm.1 x y z w

/-- Day boundary law (D1, right endpoint): `(m (Fin.last n)).realize ![x, y, z, w] = w`. -/
theorem last_realize (hm : IsDayTermSeqOn L M m) (x y z w : M) :
    (m (Fin.last n)).realize ![x, y, z, w] = w := hm.2.1 x y z w

/-- Day diagonal law (D2): `(m i).realize ![x, y, y, x] = x`. -/
theorem diag_realize (hm : IsDayTermSeqOn L M m) (i : Fin (n + 1)) (x y : M) :
    (m i).realize ![x, y, y, x] = x := hm.2.2.1 i x y

/-- Day even-step law (D3) at `i : Fin n` with `Even i.1`. -/
theorem even_step (hm : IsDayTermSeqOn L M m) (i : Fin n) (hi : Even i.val) (x w : M) :
    (m i.castSucc).realize ![x, x, w, w] = (m i.succ).realize ![x, x, w, w] := hm.2.2.2.1 i hi x w

/-- Day odd-step law (D4) at `i : Fin n` with `Odd i.1`. -/
theorem odd_step (hm : IsDayTermSeqOn L M m) (i : Fin n) (hi : Odd i.val) (x y w : M) :
    (m i.castSucc).realize ![x, y, y, w] = (m i.succ).realize ![x, y, y, w] :=
  hm.2.2.2.2 i hi x y w

/-- `IsDayTermSeqOn` pushes forward along surjective `L`-homomorphisms. -/
theorem of_surjective {N : Type w'} [L.Structure N] {φ : M →[L] N}
    (hφ : Function.Surjective φ) (hm : IsDayTermSeqOn L M m) : IsDayTermSeqOn L N m :=
  isDayTermSeqOn_iff_dayFinEqs.mpr fun e he ↦
    (isDayTermSeqOn_iff_dayFinEqs.mp hm e he).of_surjective φ hφ

/-- `IsDayTermSeqOn` restricts from `M` to any `L`-substructure `S : L.Substructure M`. -/
theorem restrictSubstructure {S : L.Substructure M} (hm : IsDayTermSeqOn L M m) :
    IsDayTermSeqOn L S m :=
  isDayTermSeqOn_iff_dayFinEqs.mpr fun e he ↦
    S.subtype.satisfiesEquation (isDayTermSeqOn_iff_dayFinEqs.mp hm e he)

/-- Binary direct products preserve `IsDayTermSeqOn`. -/
theorem prod {N : Type w'} [L.Structure N] (hM : IsDayTermSeqOn L M m)
    (hN : IsDayTermSeqOn L N m) : IsDayTermSeqOn L (M × N) m :=
  isDayTermSeqOn_iff_dayFinEqs.mpr fun e he ↦
    (isDayTermSeqOn_iff_dayFinEqs.mp hM e he).prod (isDayTermSeqOn_iff_dayFinEqs.mp hN e he)

/-- **Day's Shifting Lemma**: given Day shifting terms `m` on `M`, congruences `β, γ`, and a
reflexive, symmetric, `4`-ary term-compatible relation `ρ` with `ρ ∩ β ⊆ γ`, if `ρ a b`, `ρ c d`,
`β b c`, `γ b c`, and `β a d`, then `γ a d`. -/
theorem shiftRel (hm : IsDayTermSeqOn L M m) {ρ : M → M → Prop} {β γ : L.Congruence M}
    (hrefl : ∀ x, ρ x x) (hsymm : ∀ ⦃x y⦄, ρ x y → ρ y x)
    (hcompat : ∀ (t : L.Term (Fin 4)) ⦃x y : Fin 4 → M⦄,
      (∀ j, ρ (x j) (y j)) → ρ (t.realize x) (t.realize y))
    (hinf : ∀ ⦃u v⦄, ρ u v → β u v → γ u v) {a b c d : M} (hab : ρ a b) (hcd : ρ c d)
    (hbcβ : β b c) (hbcγ : γ b c) (had : β a d) : γ a d := by
  have hβ_to_a : ∀ (k : Fin (n + 1)) {u v : M}, β u v → β ((m k).realize ![a, u, v, d]) a :=
    fun k {u v} huv ↦ by
      have h := β.realize_term_equiv (m k) (v₁ := ![a, u, v, d]) (v₂ := ![a, u, u, a]) fun j ↦ by
        fin_cases j; exacts [β.refl a, β.refl u, β.symm huv, β.symm had]
      rwa [hm.diag_realize k a u] at h
  have hstep : ∀ i : Fin n,
      γ ((m i.castSucc).realize ![a, b, c, d]) ((m i.succ).realize ![a, b, c, d]) := fun i ↦ by
    rcases Nat.even_or_odd i.val with heven | hodd
    · have hρ₁ := hcompat (m i.castSucc) (x := ![a, b, c, d]) (y := ![a, a, d, d]) fun j ↦ by
        fin_cases j; exacts [hrefl a, hsymm hab, hcd, hrefl d]
      have hρ₂ := hcompat (m i.succ) (x := ![a, a, d, d]) (y := ![a, b, c, d]) fun j ↦ by
        fin_cases j; exacts [hrefl a, hab, hsymm hcd, hrefl d]
      have hγ₁ := hinf hρ₁ (β.trans (hβ_to_a i.castSucc hbcβ) (β.symm (hβ_to_a i.castSucc had)))
      rw [hm.even_step i heven a d] at hγ₁
      exact γ.trans hγ₁ (hinf hρ₂ (β.trans (hβ_to_a i.succ had) (β.symm (hβ_to_a i.succ hbcβ))))
    · have hγ₁ := γ.realize_term_equiv (m i.castSucc) (v₁ := ![a, b, c, d]) (v₂ := ![a, b, b, d])
        fun j ↦ by fin_cases j; exacts [γ.refl a, γ.refl b, γ.symm hbcγ, γ.refl d]
      rw [hm.odd_step i hodd a b d] at hγ₁
      refine γ.trans hγ₁ (γ.realize_term_equiv (m i.succ) fun j ↦ ?_)
      fin_cases j; exacts [γ.refl a, γ.refl b, hbcγ, γ.refl d]
  have hchain : ∀ k : Fin (n + 1), γ ((m 0).realize ![a, b, c, d]) ((m k).realize ![a, b, c, d]) :=
    Fin.induction (γ.refl _) fun i ih ↦ γ.trans ih (hstep i)
  have hlast := hchain (Fin.last n)
  rwa [hm.zero_realize a b c d, hm.last_realize a b c d] at hlast

private lemma stepChain_inf_le (hm : IsDayTermSeqOn L M m) {α β θ : L.Congruence M}
    (hθβ : θ ≤ β) (hinf : α ⊓ β ≤ θ) :
    ∀ {k : ℕ} ⦃a d : M⦄, Congruence.StepChain α θ k a d → β a d → θ a d
  | 0, _, _, h, hadβ => hinf ⟨h, hadβ⟩
  | k + 1, _, _, ⟨_, _, hab, hbc, hcd⟩, hadβ =>
    hm.shiftRel (Congruence.stepChain_refl α θ k) (Congruence.stepChain_symm α θ)
      (fun t _ _ ↦ Congruence.stepChain_realize_term α θ t)
      (hm.stepChain_inf_le hθβ hinf (k := k)) hab hcd (hθβ hbc) hbc hadβ

/-- Every `L`-structure `M` admitting Day shifting terms is congruence-modular. -/
theorem isCongruenceModular (hm : IsDayTermSeqOn L M m) : IsCongruenceModular L M := by
  refine ⟨fun {γ} α {β} hγβ x z ⟨hsup, hxzβ⟩ ↦ ?_⟩
  have hsup' : (α ⊔ (γ ⊔ α ⊓ β)) x z :=
    (sup_le (le_sup_left.trans le_sup_right) le_sup_left : γ ⊔ α ≤ α ⊔ (γ ⊔ α ⊓ β)) hsup
  obtain ⟨k, hk⟩ := Congruence.exists_stepChain_of_sup hsup'
  exact hm.stepChain_inf_le (sup_le hγβ inf_le_right) le_sup_right hk hxzβ
end IsDayTermSeqOn

/-- Every Day term sequence for `K` persists equationally across `classHSP K`. -/
theorem IsDayTermSeq.isDayTermSeqOn_of_mem_classHSP {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} {n : ℕ} {m : Fin (n + 1) → L.Term (Fin 4)}
    (hm : IsDayTermSeq K m) {B : Bundled.{w} L.Structure} (hB : B ∈ classHSP K) :
    IsDayTermSeqOn L B m :=
  isDayTermSeqOn_iff_dayFinEqs.mpr
    (forall_finEqs_classHSP (fun A hA ↦ isDayTermSeqOn_iff_dayFinEqs.mp (hm A hA)) hB)

/-- **Day's Maltsev Theorem**: over an algebraic language `L`, `classHSP K` is congruence-modular
if and only if `K` admits a Day term sequence `m : Fin (n + 1) → L.Term (Fin 4)`. -/
theorem isCongruenceModularClass_classHSP_iff {L : Language.{u, v}} [L.IsAlgebraic]
    (K : Set (Bundled.{max u w} L.Structure)) :
    IsCongruenceModularClass (classHSP K) ↔
      ∃ (n : ℕ) (m : Fin (n + 1) → L.Term (Fin 4)), IsDayTermSeq K m := by
  refine ⟨fun hmod ↦ ?_,
    fun ⟨_, _, hm⟩ B hB ↦ (hm.isDayTermSeqOn_of_mem_classHSP hB).isCongruenceModular⟩
  let V4 := ULift.{max u w} (Fin 4)
  have _ : IsModularLattice (L.Congruence (FreeAlgebra K V4)) :=
    hmod (Bundled.of (FreeAlgebra K V4)) (freeAlgebra_mem_classHSP K V4)
  let x := FreeAlgebra.iot K V4 (ULift.up 0); let y := FreeAlgebra.iot K V4 (ULift.up 1)
  let z := FreeAlgebra.iot K V4 (ULift.up 2); let w₀ := FreeAlgebra.iot K V4 (ULift.up 3)
  let α := Congruence.ker (finFreeHom K 2 ![0, 0, 1, 1])
  let β := Congruence.ker (finFreeHom K 2 ![0, 1, 1, 0])
  let γ := Congruence.ker (finFreeHom K 3 ![0, 1, 1, 2])
  have hcomp : finFreeHom K 2 ![0, 1, 1, 0] = (finFreeHom K 2 ![0, 1, 0]).comp
      (finFreeHom K 3 ![0, 1, 1, 2]) := FreeAlgebra.hom_ext fun ⟨i⟩ ↦ by fin_cases i <;> rfl
  have hγβ : γ ≤ β := fun _ _ huv ↦ by
    rw [Congruence.ker_rel] at huv ⊢; rw [hcomp, Hom.comp_apply, Hom.comp_apply, huv]
  have hxw_sup : (γ ⊔ α) x w₀ :=
    (γ ⊔ α).trans (le_sup_right (b := α) ((Congruence.ker_rel _).mpr rfl : α x y))
      ((γ ⊔ α).trans (le_sup_left (a := γ) ((Congruence.ker_rel _).mpr rfl : γ y z))
        (le_sup_right (b := α) ((Congruence.ker_rel _).mpr rfl : α z w₀)))
  have hxw_mod : (α ⊓ β ⊔ γ) x w₀ := by
    rw [sup_comm]; exact sup_inf_le_assoc_of_le α hγβ ⟨hxw_sup, (Congruence.ker_rel _).mpr rfl⟩
  obtain ⟨n, hn⟩ := Congruence.sup_rel_iff_exists_altChain.mp hxw_mod
  obtain ⟨q, hq0, hqn, hqe, hqo⟩ := exists_fin_seq_of_altChain hn
  choose t₀ ht₀ using fun i ↦ FreeAlgebra.quotMk_surjective K V4 (q i)
  have hβ_all : ∀ i : Fin (n + 1), β (q i) x := Fin.induction (hq0 ▸ β.refl x) fun j ih ↦
    (Nat.even_or_odd j.val).elim (fun hj ↦ β.trans (β.symm (hqe j hj).2) ih)
      fun hj ↦ β.trans (β.symm (hγβ (hqo j hj))) ih
  refine ⟨n, fun i ↦ (t₀ i).relabel ULift.down,
    fun A hA ↦ isDayTermSeqOn_iff_dayFinEqs.mpr fun e he ↦ ?_⟩
  rcases he with (((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
  · exact satisfiesEquation_of_quotMk_eq hA ((ht₀ 0).trans hq0)
  · exact satisfiesEquation_of_quotMk_eq hA ((ht₀ (Fin.last n)).trans hqn)
  · exact satisfiesEquation_relabel_of_ker ![0, 1, 1, 0] hA
      (s₂ := Term.var (ULift.up 0)) ((ht₀ i).symm ▸ hβ_all i)
  · exact satisfiesEquation_relabel_of_ker ![0, 0, 1, 1] hA
      ((ht₀ i.castSucc).symm ▸ (ht₀ i.succ).symm ▸ (hqe i hi).1)
  · exact satisfiesEquation_relabel_of_ker ![0, 1, 1, 2] hA
      ((ht₀ i.castSucc).symm ▸ (ht₀ i.succ).symm ▸ hqo i hi)

/-- Day's Maltsev characterization specialized to an equational variety `V`. -/
theorem IsEquationalVariety.isCongruenceModularClass_iff {L : Language.{u, v}} [L.IsAlgebraic]
    {V : Set (Bundled.{max u w} L.Structure)} (hV : IsEquationalVariety V) :
    IsCongruenceModularClass V ↔ ∃ (n : ℕ) (m : Fin (n + 1) → L.Term (Fin 4)), IsDayTermSeq V m :=
  by
  conv_lhs => rw [isEquationalVariety_iff_eq_classHSP.mp hV]
  exact isCongruenceModularClass_classHSP_iff V
end DayTerms

/-! ### Jónsson Terms, Jónsson's Maltsev Theorem, and the Commutator–Meet Identity -/

section JonssonTerms
/-- `d : Fin (n + 1) → L.Term (Fin 3)` forms *Jónsson terms* of length `n` on `M`. -/
def IsJonssonTermSeqOn (L : Language.{u, v}) (M : Type w) [L.Structure M] {n : ℕ}
    (d : Fin (n + 1) → L.Term (Fin 3)) : Prop :=
  (∀ x y z : M, (d 0).realize ![x, y, z] = x) ∧
  (∀ x y z : M, (d (Fin.last n)).realize ![x, y, z] = z) ∧
  (∀ (i : Fin (n + 1)) (x y : M), (d i).realize ![x, y, x] = x) ∧
  (∀ (i : Fin n), Even i.val → ∀ x z : M,
    (d i.castSucc).realize ![x, x, z] = (d i.succ).realize ![x, x, z]) ∧
  (∀ (i : Fin n), Odd i.val → ∀ x z : M,
    (d i.castSucc).realize ![x, z, z] = (d i.succ).realize ![x, z, z])

/-- Definitional unfolding of `IsJonssonTermSeqOn L M d`. -/
theorem isJonssonTermSeqOn_def (L : Language.{u, v}) (M : Type w) [L.Structure M] {n : ℕ}
    (d : Fin (n + 1) → L.Term (Fin 3)) : IsJonssonTermSeqOn L M d =
      ((∀ x y z : M, (d 0).realize ![x, y, z] = x) ∧
       (∀ x y z : M, (d (Fin.last n)).realize ![x, y, z] = z) ∧
       (∀ (i : Fin (n + 1)) (x y : M), (d i).realize ![x, y, x] = x) ∧
       (∀ (i : Fin n), Even i.val → ∀ x z : M,
         (d i.castSucc).realize ![x, x, z] = (d i.succ).realize ![x, x, z]) ∧
       (∀ (i : Fin n), Odd i.val → ∀ x z : M,
         (d i.castSucc).realize ![x, z, z] = (d i.succ).realize ![x, z, z])) := rfl

/-- Equational characterization of a Jónsson term sequence `IsJonssonTermSeqOn L M d`. -/
@[grind =] theorem isJonssonTermSeqOn_iff {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {n : ℕ} {d : Fin (n + 1) → L.Term (Fin 3)} : IsJonssonTermSeqOn L M d ↔
      (∀ x y z : M, (d 0).realize ![x, y, z] = x) ∧
      (∀ x y z : M, (d (Fin.last n)).realize ![x, y, z] = z) ∧
      (∀ (i : Fin (n + 1)) (x y : M), (d i).realize ![x, y, x] = x) ∧
      (∀ (i : Fin n), Even i.val → ∀ x z : M,
        (d i.castSucc).realize ![x, x, z] = (d i.succ).realize ![x, x, z]) ∧
      (∀ (i : Fin n), Odd i.val → ∀ x z : M,
        (d i.castSucc).realize ![x, z, z] = (d i.succ).realize ![x, z, z]) := Iff.rfl

/-- `d` is a *Jónsson term sequence* across `K` if `IsJonssonTermSeqOn L A d` holds on `K`. -/
def IsJonssonTermSeq {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) {n : ℕ}
    (d : Fin (n + 1) → L.Term (Fin 3)) : Prop := ∀ A ∈ K, IsJonssonTermSeqOn L A d

/-- Definitional unfolding of `IsJonssonTermSeq K d`. -/
theorem isJonssonTermSeq_def {L : Language.{u, v}} (K : Set (Bundled.{w} L.Structure)) {n : ℕ}
    (d : Fin (n + 1) → L.Term (Fin 3)) :
    IsJonssonTermSeq K d = ∀ A ∈ K, IsJonssonTermSeqOn L A d := rfl

/-- Pointwise characterization of `IsJonssonTermSeq K d` across members `A ∈ K`. -/
@[simp, grind =] theorem isJonssonTermSeq_iff {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} {n : ℕ} {d : Fin (n + 1) → L.Term (Fin 3)} :
    IsJonssonTermSeq K d ↔ ∀ A ∈ K, IsJonssonTermSeqOn L A d := Iff.rfl

private def jonssonFinEqs {L : Language.{u, v}} {n : ℕ}
    (d : Fin (n + 1) → L.Term (Fin 3)) : Set L.FinEquation :=
  {⟨3, d 0, Term.var 0⟩, ⟨3, d (Fin.last n), Term.var 2⟩} ∪
  Set.range (fun i : Fin (n + 1) ↦ (⟨2, (d i).relabel ![0, 1, 0], Term.var 0⟩ : L.FinEquation)) ∪
  {e | ∃ (i : Fin n) (_ : Even i.val),
    e = ⟨2, (d i.castSucc).relabel ![0, 0, 1], (d i.succ).relabel ![0, 0, 1]⟩} ∪
  {e | ∃ (i : Fin n) (_ : Odd i.val),
    e = ⟨2, (d i.castSucc).relabel ![0, 1, 1], (d i.succ).relabel ![0, 1, 1]⟩}

private lemma isJonssonTermSeqOn_iff_jonssonFinEqs {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {n : ℕ} {d : Fin (n + 1) → L.Term (Fin 3)} :
    IsJonssonTermSeqOn L M d ↔ ∀ e ∈ jonssonFinEqs d, SatisfiesEquation M e.2.1 e.2.2 := by
  have ht3 : ∀ v : Fin 3 → M, ![v 0, v 1, v 2] = v := fun v ↦ funext fun j ↦ by
    fin_cases j <;> rfl
  refine ⟨fun ⟨h1, h2, h3, h4, h5⟩ e he ↦ ?_, fun h ↦
    ⟨fun x y z ↦ satisfiesEquation_iff.mp (h _ (.inl (.inl (.inl (.inl rfl))))) ![x, y, z],
     fun x y z ↦ satisfiesEquation_iff.mp (h _ (.inl (.inl (.inl (.inr rfl))))) ![x, y, z],
     fun i x y ↦ by
       have h₀ := satisfiesEquation_iff.mp (h _ (.inl (.inl (.inr ⟨i, rfl⟩)))) ![x, y]
       rwa [Term.realize_relabel, Term.realize_var, ← ht3 (_ ∘ _)] at h₀,
     fun i hi x z ↦ by
       have h₀ := satisfiesEquation_iff.mp (h _ (.inl (.inr ⟨i, hi, rfl⟩))) ![x, z]
       rwa [Term.realize_relabel, Term.realize_relabel, ← ht3 (_ ∘ _)] at h₀,
     fun i hi x z ↦ by
       have h₀ := satisfiesEquation_iff.mp (h _ (.inr ⟨i, hi, rfl⟩)) ![x, z]
       rwa [Term.realize_relabel, Term.realize_relabel, ← ht3 (_ ∘ _)] at h₀⟩⟩
  rcases he with (((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
  · exact satisfiesEquation_iff.mpr fun v ↦ ht3 v ▸ h1 _ _ _
  · exact satisfiesEquation_iff.mpr fun v ↦ ht3 v ▸ h2 _ _ _
  · exact satisfiesEquation_iff.mpr fun u ↦ by
      rw [Term.realize_relabel, Term.realize_var, ← ht3 (_ ∘ _)]; exact h3 i _ _
  · exact satisfiesEquation_iff.mpr fun u ↦ by
      rw [Term.realize_relabel, Term.realize_relabel, ← ht3 (_ ∘ _)]; exact h4 i hi _ _
  · exact satisfiesEquation_iff.mpr fun u ↦ by
      rw [Term.realize_relabel, Term.realize_relabel, ← ht3 (_ ∘ _)]; exact h5 i hi _ _

/-- Substituting `(1 + |ι|)`-ary polynomial operations into `t : L.Term V` yields `IsPolyOp`. -/
theorem IsPolyOp.realize_term {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {V ι : Type*} (t : L.Term V) {g : V → M → (ι → M) → M} (hg : ∀ k : V, IsPolyOp L (g k)) :
    IsPolyOp L (fun a u ↦ t.realize (fun k ↦ g k a u)) := by
  induction t with | var k => exact hg k | func f _ ih => exact .funMap f ih

namespace IsJonssonTermSeqOn
/-- Indexed direct products preserve `IsJonssonTermSeqOn` coordinatewise. -/
theorem pi {L : Language.{u, v}} {ι : Type*} {M : ι → Type w} [∀ i, L.Structure (M i)]
    {n : ℕ} {d : Fin (n + 1) → L.Term (Fin 3)}
    (h : ∀ j, IsJonssonTermSeqOn L (M j) d) : IsJonssonTermSeqOn L (∀ j, M j) d :=
  isJonssonTermSeqOn_iff_jonssonFinEqs.mpr fun e he ↦
    SatisfiesEquation.pi fun j ↦ isJonssonTermSeqOn_iff_jonssonFinEqs.mp (h j) e he
variable {L : Language.{u, v}} {M : Type w} [L.Structure M] {n : ℕ}
  {d : Fin (n + 1) → L.Term (Fin 3)}
/-- Jónsson boundary law (J1, left endpoint): `(d 0).realize ![x, y, z] = x`. -/
theorem zero_realize (hd : IsJonssonTermSeqOn L M d) (x y z : M) : (d 0).realize ![x, y, z] = x :=
  hd.1 x y z

/-- Jónsson boundary law (J1, right endpoint): `(d (Fin.last n)).realize ![x, y, z] = z`. -/
theorem last_realize (hd : IsJonssonTermSeqOn L M d) (x y z : M) :
    (d (Fin.last n)).realize ![x, y, z] = z := hd.2.1 x y z

/-- Jónsson majority-diagonal law (J2): `(d i).realize ![x, y, x] = x`. -/
theorem diag_realize (hd : IsJonssonTermSeqOn L M d) (i : Fin (n + 1)) (x y : M) :
    (d i).realize ![x, y, x] = x := hd.2.2.1 i x y

/-- Jónsson even-step law (J3) at `i : Fin n` with `Even i.1`. -/
theorem even_step (hd : IsJonssonTermSeqOn L M d) (i : Fin n) (hi : Even i.val) (x z : M) :
    (d i.castSucc).realize ![x, x, z] = (d i.succ).realize ![x, x, z] := hd.2.2.2.1 i hi x z

/-- Jónsson odd-step law (J4) at `i : Fin n` with `Odd i.1`. -/
theorem odd_step (hd : IsJonssonTermSeqOn L M d) (i : Fin n) (hi : Odd i.val) (x z : M) :
    (d i.castSucc).realize ![x, z, z] = (d i.succ).realize ![x, z, z] := hd.2.2.2.2 i hi x z

/-- `IsJonssonTermSeqOn` pushes forward along surjective `L`-homomorphisms. -/
theorem of_surjective {N : Type w'} [L.Structure N] {φ : M →[L] N}
    (hφ : Function.Surjective φ) (hd : IsJonssonTermSeqOn L M d) : IsJonssonTermSeqOn L N d :=
  isJonssonTermSeqOn_iff_jonssonFinEqs.mpr fun e he ↦
    (isJonssonTermSeqOn_iff_jonssonFinEqs.mp hd e he).of_surjective φ hφ

/-- `IsJonssonTermSeqOn` restricts from `M` to any `L`-substructure `S : L.Substructure M`. -/
theorem restrictSubstructure {S : L.Substructure M} (hd : IsJonssonTermSeqOn L M d) :
    IsJonssonTermSeqOn L S d :=
  isJonssonTermSeqOn_iff_jonssonFinEqs.mpr fun e he ↦
    S.subtype.satisfiesEquation (isJonssonTermSeqOn_iff_jonssonFinEqs.mp hd e he)

/-- Binary direct products preserve `IsJonssonTermSeqOn`. -/
theorem prod {N : Type w'} [L.Structure N] (hM : IsJonssonTermSeqOn L M d)
    (hN : IsJonssonTermSeqOn L N d) : IsJonssonTermSeqOn L (M × N) d :=
  isJonssonTermSeqOn_iff_jonssonFinEqs.mpr fun e he ↦
    (isJonssonTermSeqOn_iff_jonssonFinEqs.mp hM e he).prod
      (isJonssonTermSeqOn_iff_jonssonFinEqs.mp hN e he)

/-- Every `L`-structure `M` admitting Jónsson terms is congruence-distributive. -/
theorem isCongruenceDistributive (hd : IsJonssonTermSeqOn L M d) :
    IsCongruenceDistributive L M := by
  refine IsDistribLattice.of_inf_sup_le fun α β γ x z ⟨hα, hβγ⟩ ↦ ?_
  let θ : L.Congruence M := α ⊓ β ⊔ α ⊓ γ
  have hα_mid : ∀ (i : Fin (n + 1)) (y : M), α ((d i).realize ![x, y, z]) x := fun i y ↦ by
    have h := α.realize_term_equiv (d i) (v₁ := ![x, y, z]) (v₂ := ![x, y, x]) fun j ↦ by
      fin_cases j; exacts [α.refl x, α.refl y, α.symm hα]
    rwa [hd.diag_realize i x y] at h
  have hwalk : ∀ (i : Fin (n + 1)) (w : M),
      Relation.ReflTransGen (fun u v ↦ β u v ∨ γ u v) x w →
      θ ((d i).realize ![x, x, z]) ((d i).realize ![x, w, z]) := fun i w hw ↦ by
    induction hw with
    | refl => exact θ.refl _
    | @tail u v _ hs ih =>
      refine θ.trans ih ?_
      have hα_uv := α.trans (hα_mid i u) (α.symm (hα_mid i v))
      rcases hs with hβ_uv | hγ_uv
      · refine le_sup_left (a := α ⊓ β) ⟨hα_uv, β.realize_term_equiv (d i) fun j ↦ ?_⟩
        fin_cases j; exacts [β.refl x, hβ_uv, β.refl z]
      · refine le_sup_right (b := α ⊓ γ) ⟨hα_uv, γ.realize_term_equiv (d i) fun j ↦ ?_⟩
        fin_cases j; exacts [γ.refl x, hγ_uv, γ.refl z]
  have hθ_bridge := fun i ↦ hwalk i z (Congruence.sup_rel_iff_reflTransGen.mp hβγ)
  have hstep : ∀ i : Fin n,
      θ ((d i.castSucc).realize ![x, x, z]) ((d i.succ).realize ![x, x, z]) := fun i ↦ by
    rcases Nat.even_or_odd i.val with heven | hodd
    · rw [hd.even_step i heven x z]; exact θ.refl _
    · have hmid := hθ_bridge i.castSucc
      rw [hd.odd_step i hodd x z] at hmid; exact θ.trans hmid (θ.symm (hθ_bridge i.succ))
  have hchain : ∀ k : Fin (n + 1), θ ((d 0).realize ![x, x, z]) ((d k).realize ![x, x, z]) :=
    Fin.induction (θ.refl _) fun i ih ↦ θ.trans ih (hstep i)
  have hlast := hchain (Fin.last n)
  rwa [hd.zero_realize x x z, hd.last_realize x x z] at hlast

/-- **Jónsson's Commutator–Meet Theorem**: on any `L`-structure `M` admitting Jónsson terms `d`,
the congruence commutator coincides with the lattice meet: `α.commutator β = α ⊓ β`. -/
theorem commutator_eq_inf (hd : IsJonssonTermSeqOn L M d) (α β : L.Congruence M) :
    α.commutator β = α ⊓ β := by
  refine le_antisymm (Congruence.commutator_le_inf α β) fun x z ⟨hα, hβ⟩ ↦ ?_
  let δ : L.Congruence M := α.commutator β
  have hC : CentralizesMod L α β δ := Congruence.centralizesMod_commutator α β
  have hp : ∀ i : Fin (n + 1),
      IsPolyOp L (fun (a : M) (u : Fin 1 → M) ↦ (d i).realize ![x, a, u 0]) := fun i ↦
    IsPolyOp.realize_term (d i) (g := fun k a u ↦ (![x, a, u 0] : Fin 3 → M) k) fun k ↦ by
      fin_cases k; exacts [.const x, .fst, .proj 0]
  have hshift : ∀ i : Fin (n + 1),
      δ x ((d i).realize ![x, x, z]) ↔ δ x ((d i).realize ![x, z, z]) := fun i ↦ by
    have hxx := hd.diag_realize i x x; have hzx := hd.diag_realize i x z
    refine ⟨fun h₁ ↦ ?_, fun h₂ ↦ ?_⟩
    · have hpre : δ ((d i).realize ![x, x, (fun _ : Fin 1 ↦ x) 0])
          ((d i).realize ![x, x, (fun _ : Fin 1 ↦ z) 0]) := hxx.symm ▸ h₁
      simpa only [hzx] using hC 1 _ (hp i) hα (fun _ ↦ hβ) hpre
    · have hpre : δ ((d i).realize ![x, z, (fun _ : Fin 1 ↦ x) 0])
          ((d i).realize ![x, z, (fun _ : Fin 1 ↦ z) 0]) := hzx.symm ▸ h₂
      simpa only [hxx] using hC 1 _ (hp i) (α.symm hα) (fun _ ↦ hβ) hpre
  have hall : ∀ i : Fin (n + 1),
      δ x ((d i).realize ![x, x, z]) ∧ δ x ((d i).realize ![x, z, z]) :=
    Fin.induction
      (let h0 : δ x ((d 0).realize ![x, x, z]) := (hd.zero_realize x x z).symm ▸ δ.refl x
       ⟨h0, (hshift 0).mp h0⟩)
      fun k ih ↦ (Nat.even_or_odd k.val).elim
        (fun hk ↦ let h₁ := (hd.even_step k hk x z) ▸ ih.1; ⟨h₁, (hshift k.succ).mp h₁⟩)
        fun hk ↦ let h₂ := (hd.odd_step k hk x z) ▸ ih.2; ⟨(hshift k.succ).mpr h₂, h₂⟩
  exact (hd.last_realize x x z) ▸ (hall (Fin.last n)).1
end IsJonssonTermSeqOn

/-- Every Jónsson term sequence for `K` persists equationally across `classHSP K`. -/
theorem IsJonssonTermSeq.isJonssonTermSeqOn_of_mem_classHSP {L : Language.{u, v}}
    {K : Set (Bundled.{w} L.Structure)} {n : ℕ} {d : Fin (n + 1) → L.Term (Fin 3)}
    (hd : IsJonssonTermSeq K d) {B : Bundled.{w} L.Structure} (hB : B ∈ classHSP K) :
    IsJonssonTermSeqOn L B d :=
  isJonssonTermSeqOn_iff_jonssonFinEqs.mpr
    (forall_finEqs_classHSP (fun A hA ↦ isJonssonTermSeqOn_iff_jonssonFinEqs.mp (hd A hA)) hB)

/-- **Jónsson's Maltsev Theorem**: over an algebraic language `L`, `classHSP K` is
congruence-distributive iff `K` admits Jónsson terms `d : Fin (n + 1) → L.Term (Fin 3)`. -/
theorem isCongruenceDistributiveClass_classHSP_iff {L : Language.{u, v}} [L.IsAlgebraic]
    (K : Set (Bundled.{max u w} L.Structure)) :
    IsCongruenceDistributiveClass (classHSP K) ↔
      ∃ (n : ℕ) (d : Fin (n + 1) → L.Term (Fin 3)), IsJonssonTermSeq K d := by
  refine ⟨fun hdist ↦ ?_,
    fun ⟨_, _, hd⟩ B hB ↦ (hd.isJonssonTermSeqOn_of_mem_classHSP hB).isCongruenceDistributive⟩
  let V3 := ULift.{max u w} (Fin 3)
  have _ : IsDistribLattice (L.Congruence (FreeAlgebra K V3)) :=
    hdist (Bundled.of (FreeAlgebra K V3)) (freeAlgebra_mem_classHSP K V3)
  let x := FreeAlgebra.iot K V3 (ULift.up 0); let y := FreeAlgebra.iot K V3 (ULift.up 1)
  let z := FreeAlgebra.iot K V3 (ULift.up 2)
  let α := Congruence.ker (finFreeHom K 2 ![0, 1, 0])
  let β := Congruence.ker (finFreeHom K 2 ![0, 0, 1])
  let γ := Congruence.ker (finFreeHom K 2 ![0, 1, 1])
  have hxz_in : (α ⊓ (β ⊔ γ)) x z :=
    ⟨(Congruence.ker_rel _).mpr rfl, (β ⊔ γ).trans
      (le_sup_left (a := β) ((Congruence.ker_rel _).mpr rfl : β x y))
      (le_sup_right (b := γ) ((Congruence.ker_rel _).mpr rfl : γ y z))⟩
  rw [IsDistribLattice.inf_sup_left] at hxz_in
  obtain ⟨n, hn⟩ := Congruence.sup_rel_iff_exists_altChain.mp hxz_in
  obtain ⟨q, hq0, hqn, hqe, hqo⟩ := exists_fin_seq_of_altChain hn
  choose t₀ ht₀ using fun i ↦ FreeAlgebra.quotMk_surjective K V3 (q i)
  have hα_all : ∀ i : Fin (n + 1), α (q i) x := Fin.induction (hq0 ▸ α.refl x) fun j ih ↦
    (Nat.even_or_odd j.val).elim (fun hj ↦ α.trans (α.symm (hqe j hj).1) ih)
      fun hj ↦ α.trans (α.symm (hqo j hj).1) ih
  refine ⟨n, fun i ↦ (t₀ i).relabel ULift.down,
    fun A hA ↦ isJonssonTermSeqOn_iff_jonssonFinEqs.mpr fun e he ↦ ?_⟩
  rcases he with (((rfl | rfl) | ⟨i, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩
  · exact satisfiesEquation_of_quotMk_eq hA ((ht₀ 0).trans hq0)
  · exact satisfiesEquation_of_quotMk_eq hA ((ht₀ (Fin.last n)).trans hqn)
  · exact satisfiesEquation_relabel_of_ker ![0, 1, 0] hA
      (s₂ := Term.var (ULift.up 0)) ((ht₀ i).symm ▸ hα_all i)
  · exact satisfiesEquation_relabel_of_ker ![0, 0, 1] hA
      ((ht₀ i.castSucc).symm ▸ (ht₀ i.succ).symm ▸ (hqe i hi).2)
  · exact satisfiesEquation_relabel_of_ker ![0, 1, 1] hA
      ((ht₀ i.castSucc).symm ▸ (ht₀ i.succ).symm ▸ (hqo i hi).2)

/-- Jónsson's Maltsev characterization specialized to an equational variety `V`. -/
theorem IsEquationalVariety.isCongruenceDistributiveClass_iff {L : Language.{u, v}} [L.IsAlgebraic]
    {V : Set (Bundled.{max u w} L.Structure)} (hV : IsEquationalVariety V) :
    IsCongruenceDistributiveClass V ↔
      ∃ (n : ℕ) (d : Fin (n + 1) → L.Term (Fin 3)), IsJonssonTermSeq V d := by
  conv_lhs => rw [isEquationalVariety_iff_eq_classHSP.mp hV]
  exact isCongruenceDistributiveClass_classHSP_iff V

/-- **Commutator–Meet Identity in Congruence-Distributive Varieties**: over an algebraic language
`L`, if `classHSP K` is congruence-distributive, then `α.commutator β = α ⊓ β` holds on `B`. -/
theorem commutator_eq_inf_of_isCongruenceDistributiveClass {L : Language.{u, v}} [L.IsAlgebraic]
    {K : Set (Bundled.{max u w} L.Structure)} (hK : IsCongruenceDistributiveClass (classHSP K))
    {B : Type (max u w)} [L.Structure B] (hB : Bundled.of (c := L.Structure) B ∈ classHSP K)
    (α β : L.Congruence B) : α.commutator β = α ⊓ β := by
  obtain ⟨_, _, hd⟩ := (isCongruenceDistributiveClass_classHSP_iff K).mp hK
  exact (hd.isJonssonTermSeqOn_of_mem_classHSP hB).commutator_eq_inf α β
end JonssonTerms

/-! ### Three-Way Modular and Distributive Separation Models -/

section SeparationModels
/-- Arity-indexed signature for lattices with two binary operations `inf` (`⊓`) and `sup` (`⊔`). -/
inductive LatOp : ℕ → Type
  /-- Binary meet symbol of arity `2`. -/
  | inf : LatOp 2
  /-- Binary join symbol of arity `2`. -/
  | sup : LatOp 2

/-- Algebraic first-order language `latLanguage` generated by two binary lattice operations. -/
def latLanguage : Language.{0, 0} := ⟨LatOp, fun _ ↦ Empty⟩

/-- `latLanguage` has empty relation types at every arity and is therefore algebraic. -/
instance instIsAlgebraicLatLanguage : latLanguage.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Two-element distributive lattice carrier equipping `Bool` with `&&` and `||`. -/
@[ext] structure BoolLat : Type where
  /-- Construct an element of `BoolLat` from `Bool`. -/
  ofBool ::
  /-- Underlying Boolean value of `BoolLat`. -/
  toBool : Bool

namespace BoolLat
/-- Decidable equality on `BoolLat`. -/
instance instDecidableEq : DecidableEq BoolLat :=
  fun a b ↦ decidable_of_iff (a.toBool = b.toBool) BoolLat.ext_iff.symm

/-- Explicit two-element `Fintype` instance on `BoolLat`. -/
instance instFintype : Fintype BoolLat := ⟨{⟨false⟩, ⟨true⟩}, by rintro ⟨_ | _⟩ <;> simp⟩

/-- `BoolLat` has two distinct elements `⟨false⟩` and `⟨true⟩`. -/
instance instNontrivial : Nontrivial BoolLat :=
  ⟨⟨false⟩, ⟨true⟩, fun h ↦ Bool.false_ne_true (congrArg BoolLat.toBool h)⟩

/-- `latLanguage`-structure on `BoolLat` interpreting meet as `&&` and join as `||`. -/
instance instStructure : latLanguage.Structure BoolLat where
  funMap f x := match f with
    | .inf => ⟨(x 0).toBool && (x 1).toBool⟩
    | .sup => ⟨(x 0).toBool || (x 1).toBool⟩
  RelMap r _ := Empty.elim r

/-- Evaluation of the meet symbol `LatOp.inf` on `BoolLat` as Boolean conjunction. -/
@[simp, grind =] theorem funMap_inf (x : Fin 2 → BoolLat) :
    Structure.funMap (L := latLanguage) LatOp.inf x = ⟨(x 0).toBool && (x 1).toBool⟩ := rfl

/-- Evaluation of the join symbol `LatOp.sup` on `BoolLat` as Boolean disjunction. -/
@[simp, grind =] theorem funMap_sup (x : Fin 2 → BoolLat) :
    Structure.funMap (L := latLanguage) LatOp.sup x = ⟨(x 0).toBool || (x 1).toBool⟩ := rfl

/-- Eta reduction for `BoolLat.ofBool` and `BoolLat.toBool`. -/
@[simp] theorem mk_toBool (x : BoolLat) : ofBool x.toBool = x := rfl
end BoolLat

/-- Binary meet term constructor `t₁ ⊓ t₂` over `latLanguage`. -/
def latInfTerm {α : Type*} (t₁ t₂ : latLanguage.Term α) : latLanguage.Term α :=
  Term.func (L := latLanguage) LatOp.inf (Fin.cases t₁ fun _ ↦ t₂)

/-- Binary join term constructor `t₁ ⊔ t₂` over `latLanguage`. -/
def latSupTerm {α : Type*} (t₁ t₂ : latLanguage.Term α) : latLanguage.Term α :=
  Term.func (L := latLanguage) LatOp.sup (Fin.cases t₁ fun _ ↦ t₂)

/-- Length-`2` Jónsson term sequence `(x₀, median(x₀, x₁, x₂), x₂)` over `latLanguage`. -/
def boolLatJonssonTerms : Fin 3 → latLanguage.Term (Fin 3)
  | 0 => Term.var 0
  | 1 => latSupTerm
      (latSupTerm (latInfTerm (Term.var 0) (Term.var 1)) (latInfTerm (Term.var 1) (Term.var 2)))
      (latInfTerm (Term.var 2) (Term.var 0))
  | 2 => Term.var 2

/-- `boolLatJonssonTerms` satisfies Jónsson identities (J1)–(J4) on `BoolLat`. -/
theorem isJonssonTermSeqOn_boolLat :
    IsJonssonTermSeqOn latLanguage BoolLat boolLatJonssonTerms := by
  refine ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl, fun i ⟨x⟩ ⟨y⟩ ↦ ?_, fun i hi ⟨x⟩ ⟨z⟩ ↦ ?_,
    fun i hi ⟨x⟩ ⟨z⟩ ↦ ?_⟩
  · fin_cases i
    exacts [rfl, BoolLat.ext <|
      (by decide : ∀ a b : Bool, (((a && b) || (b && a)) || (a && a)) = a) x y, rfl]
  · fin_cases i
    exacts [BoolLat.ext <|
      (by decide : ∀ a c : Bool, a = (((a && a) || (a && c)) || (c && a))) x z,
      (Nat.not_even_one hi).elim]
  · fin_cases i
    exacts [(Nat.not_odd_zero hi).elim, BoolLat.ext <|
      (by decide : ∀ a c : Bool, (((a && c) || (c && c)) || (c && a)) = c) x z]

/-- The variety `classHSP {Bundled.of BoolLat}` is congruence-distributive. -/
theorem isCongruenceDistributiveClass_classHSP_boolLat :
    IsCongruenceDistributiveClass (classHSP {Bundled.of (c := latLanguage.Structure) BoolLat}) :=
  (isCongruenceDistributiveClass_classHSP_iff.{0, 0, 0} _).mpr
    ⟨2, boolLatJonssonTerms, by rintro A rfl; exact isJonssonTermSeqOn_boolLat⟩

/-- Binary operation term constructor `t₁ * t₂` over `binLanguage`. -/
def binMulTerm {α : Type*} (t₁ t₂ : binLanguage.Term α) : binLanguage.Term α :=
  Term.func binOp (Fin.cases t₁ fun _ ↦ t₂)

/-- Length-`2` Day shifting terms `(x₀, (x₁ * x₂) * x₃, x₃)` over `binLanguage`. -/
def boolXorDayTerms : Fin 3 → binLanguage.Term (Fin 4)
  | 0 => Term.var 0
  | 1 => binMulTerm (binMulTerm (Term.var 1) (Term.var 2)) (Term.var 3)
  | 2 => Term.var 3

/-- `boolXorDayTerms` satisfies Day shifting identities (D1)–(D4) on `BoolXor`. -/
theorem isDayTermSeqOn_boolXor : IsDayTermSeqOn binLanguage BoolXor boolXorDayTerms := by
  refine ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun i ⟨x⟩ ⟨y⟩ ↦ ?_, fun i hi ⟨x⟩ ⟨w⟩ ↦ ?_,
    fun i hi ⟨_⟩ ⟨y⟩ ⟨w⟩ ↦ ?_⟩
  · fin_cases i
    exacts [rfl, BoolXor.ext <| (by decide : ∀ a b : Bool, ((b != b) != a) = a) x y, rfl]
  · fin_cases i
    exacts [BoolXor.ext <| (by decide : ∀ a d : Bool, a = ((a != d) != d)) x w,
      (Nat.not_even_one hi).elim]
  · fin_cases i
    exacts [(Nat.not_odd_zero hi).elim,
      BoolXor.ext <| (by decide : ∀ b d : Bool, ((b != b) != d) = d) y w]

/-- The variety `classHSP {Bundled.of BoolXor}` is congruence-modular. -/
theorem isCongruenceModularClass_classHSP_boolXor :
    IsCongruenceModularClass (classHSP {Bundled.of (c := binLanguage.Structure) BoolXor}) :=
  (isCongruenceModularClass_classHSP_iff.{0, 0, 0} _).mpr
    ⟨2, boolXorDayTerms, by rintro A rfl; exact isDayTermSeqOn_boolXor⟩

/-- `BoolXor × BoolXor` is not congruence-distributive: `ker fst`, `ker snd`, and
`ker boolXorAddHom` form a copy of the diamond lattice `M₃`. -/
theorem not_isCongruenceDistributive_boolXor_prod :
    ¬ IsCongruenceDistributive binLanguage (BoolXor × BoolXor) := by
  intro hdist
  let _ : IsDistribLattice (binLanguage.Congruence (BoolXor × BoolXor)) := hdist
  let kerFst := Congruence.ker (Hom.fst binLanguage BoolXor BoolXor)
  let kerSnd := Congruence.ker (Hom.snd binLanguage BoolXor BoolXor)
  let kerDiag := Congruence.ker boolXorAddHom
  have hmem : (kerDiag ⊓ (kerFst ⊔ kerSnd)) (⟨false⟩, ⟨false⟩) (⟨true⟩, ⟨true⟩) :=
    ⟨(Congruence.ker_rel boolXorAddHom).mpr rfl, (kerFst ⊔ kerSnd).trans
      (le_sup_left (a := kerFst) (x := (⟨false⟩, ⟨false⟩)) (y := (⟨false⟩, ⟨true⟩))
        ((Congruence.ker_rel _).mpr rfl))
      (le_sup_right (b := kerSnd) (x := (⟨false⟩, ⟨true⟩)) (y := (⟨true⟩, ⟨true⟩))
        ((Congruence.ker_rel _).mpr rfl))⟩
  rw [IsDistribLattice.inf_sup_left] at hmem
  have hle : kerDiag ⊓ kerFst ⊔ kerDiag ⊓ kerSnd ≤ ⊥ :=
    sup_le
      (fun ⟨⟨a₁⟩, ⟨b₁⟩⟩ ⟨⟨a₂⟩, ⟨b₂⟩⟩ h ↦ by
        simp only [Congruence.inf_rel, kerDiag, kerFst, Congruence.ker_rel, Congruence.bot_rel,
          Hom.fst_apply, boolXorAddHom_apply, BoolXor.ext_iff, Prod.mk.injEq] at h ⊢
        revert h a₁ b₁ a₂ b₂; decide)
      (fun ⟨⟨a₁⟩, ⟨b₁⟩⟩ ⟨⟨a₂⟩, ⟨b₂⟩⟩ h ↦ by
        simp only [Congruence.inf_rel, kerDiag, kerSnd, Congruence.ker_rel, Congruence.bot_rel,
          Hom.snd_apply, boolXorAddHom_apply, BoolXor.ext_iff, Prod.mk.injEq] at h ⊢
        revert h a₁ b₁ a₂ b₂; decide)
  exact Bool.false_ne_true (congrArg (fun p : BoolXor × BoolXor ↦ p.1.toBool)
    (Congruence.bot_rel.mp (hle hmem)))

/-- `{Bundled.of BoolXor}` admits no Jónsson term sequence of any length. -/
theorem not_isJonssonTermSeq_boolXor {n : ℕ} (d : Fin (n + 1) → binLanguage.Term (Fin 3)) :
    ¬ IsJonssonTermSeq {Bundled.of (c := binLanguage.Structure) BoolXor} d := fun hd ↦
  let hmem := subset_classHSP _
    (Set.mem_singleton (Bundled.of (c := binLanguage.Structure) BoolXor))
  not_isCongruenceDistributive_boolXor_prod <|
    (isCongruenceDistributiveClass_classHSP_iff.{0, 0, 0} _).mpr ⟨n, d, hd⟩
      (Bundled.of (c := binLanguage.Structure) (BoolXor × BoolXor))
      (prod_mem_classHSP hmem hmem)

/-- Canonical `Language.empty`-structure on `Fin 4` with empty function and relation maps. -/
instance instEmptyLanguageStructureFin4 : Language.empty.Structure (Fin 4) :=
  ⟨fun f _ ↦ Empty.elim f, fun r _ ↦ Empty.elim r⟩

private def emptyHomOfFn {A B : Type*} [Language.empty.Structure A] [Language.empty.Structure B]
    (f : A → B) : A →[Language.empty] B := ⟨f, fun g _ ↦ Empty.elim g, fun r _ ↦ Empty.elim r⟩

private lemma emptyHomOfFn_apply {A B : Type*} [Language.empty.Structure A]
    [Language.empty.Structure B] (f : A → B) (x : A) : emptyHomOfFn f x = f x := rfl

/-- Over `Language.empty`, `Fin 4` is not congruence-modular, witnessed by embedding `N₅`. -/
theorem not_isCongruenceModular_empty_fin4 : ¬ IsCongruenceModular Language.empty (Fin 4) := by
  intro hmod
  let _ : IsModularLattice (Language.empty.Congruence (Fin 4)) := hmod
  let γ := Congruence.ker (emptyHomOfFn fun n : Fin 4 ↦ if n = 1 then 0 else n)
  let β := Congruence.ker (emptyHomOfFn fun n : Fin 4 ↦ if n = 1 then 0 else if n = 3 then 2 else n)
  let α := Congruence.ker (emptyHomOfFn fun n : Fin 4 ↦ if n = 2 then 0 else if n = 3 then 1 else n)
  have hγβ : γ ≤ β := fun x y hxy ↦ by
    simp only [γ, β, Congruence.ker_rel, emptyHomOfFn_apply] at hxy ⊢; revert hxy x y; decide
  have h23 : ((γ ⊔ α) ⊓ β) 2 3 :=
    ⟨(γ ⊔ α).trans (le_sup_right (b := α) ((Congruence.ker_rel _).mpr rfl : α 2 0))
      ((γ ⊔ α).trans (le_sup_left (a := γ) ((Congruence.ker_rel _).mpr rfl : γ 0 1))
        (le_sup_right (b := α) ((Congruence.ker_rel _).mpr rfl : α 1 3))),
     (Congruence.ker_rel _).mpr rfl⟩
  have hmod_step : (γ ⊔ α ⊓ β) 2 3 := sup_inf_le_assoc_of_le α hγβ h23
  have hbot : α ⊓ β = ⊥ := Congruence.ext fun x y ↦ by
    simp only [Congruence.inf_rel, α, β, Congruence.ker_rel, Congruence.bot_rel, emptyHomOfFn_apply]
    revert x y; decide
  rw [hbot, sup_bot_eq] at hmod_step
  have h23_γ : (if (2 : Fin 4) = 1 then (0 : Fin 4) else 2) =
      (if (3 : Fin 4) = 1 then (0 : Fin 4) else 3) := (Congruence.ker_rel _).mp hmod_step
  revert h23_γ; decide

/-- Over `Language.empty`, `Fin 4` admits no Day shifting term sequence of any length. -/
theorem not_isDayTermSeqOn_empty_fin4 {n : ℕ} (m : Fin (n + 1) → Language.empty.Term (Fin 4)) :
    ¬ IsDayTermSeqOn Language.empty (Fin 4) m :=
  fun hm ↦ not_isCongruenceModular_empty_fin4 hm.isCongruenceModular
end SeparationModels

end FirstOrder.Language
