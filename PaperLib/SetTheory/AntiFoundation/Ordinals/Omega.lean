module

public import PaperLib.SetTheory.AntiFoundation.Combinators

/-!
# Least Inductive Set $\omega^V$, Internal $\omega$-Induction, and $\omega$-Recursion

This module develops the internal natural numbers $\omega^V$, internal $\omega$-induction,
internal $\omega$-recursion, and internal dependent choice inside an arbitrary first-order model
`(V : Type u) [Language.set.Structure V]` of `zfcMinusTheory` (valid in arbitrary, possibly
$\omega$-nonstandard models):

1. **Transitive and inductive sets**: `IsTransitiveSet`, `IsInductiveSet`, `UniformFODef`
   definability, and basic closure properties.
2. **Least inductive set $\omega^V$ and internal $\omega$-induction**: `omegaSet`,
   `omegaSet_induction`, `UniformFODef.eq_omegaSet`, `UniformFODef.mem_omegaSet`,
   `omegaSet_zero_or_succ`, `isTransitiveSet_omegaSet`, `mem_omegaSet_isTransitiveSet`,
   `mem_omegaSet_notMem_self`, `mem_omegaSet_trichotomy`, `exists_min_omegaSet`, and `natEmbed`.
3. **Internal $\omega$-recursion and dependent choice**: `IsOmegaApprox`,
   `exists_omegaSeq_of_formula` (via finite $n$-step approximations and Replacement),
   `exists_omegaSeq_of_map`, and `exists_omega_chain_of_total`.

## Main declarations

* `FirstOrder.Language.FODefOn.letUnique₁`, `FirstOrder.Language.FODefOn.snoc₃`.
* `FirstOrder.Language.IsTransitiveSet`, `IsInductiveSet`, `omegaSet`, `omegaSet_induction`,
  `UniformFODef.eq_omegaSet`, `UniformFODef.mem_omegaSet`, `omegaSet_zero_or_succ`,
  `isTransitiveSet_omegaSet`, `mem_omegaSet_isTransitiveSet`, `mem_omegaSet_notMem_self`,
  `mem_omegaSet_trichotomy`, `exists_min_omegaSet`, `natEmbed`.
* `FirstOrder.Language.IsOmegaApprox`, `exists_omegaSeq_of_formula`, `exists_omegaSeq_of_map`,
  `exists_omega_chain_of_total`.

## References

* Daheng Ju, *A new kind of anti-foundation axioms*, arXiv:2608.21682 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

universe u

open FirstOrder

namespace FirstOrder.Language

open Structure

/-! ### 0. Auxiliary first-order definability helpers -/

/-- Functional substitution into a `FODefOn` predicate at the last coordinate. -/
theorem FODefOn.letUnique₁ {V : Type u} [Language.set.Structure V] {n : ℕ}
    (F : (Fin n → V) → V) {P : (Fin (n + 1) → V) → Prop}
    (hF : FODefOn V (fun ys : Fin (n + 1) → V ↦ ys (Fin.last n) = F (Fin.init ys)))
    (hP : FODefOn V P) :
    FODefOn V (fun xs : Fin n → V ↦ P (Fin.snoc xs (F xs))) :=
  (hF.and hP).ex.congr fun xs ↦ by
    simp only [Fin.snoc_last, Fin.init_snoc]
    exact ⟨fun ⟨z, hz, hp⟩ ↦ hz ▸ hp, fun hp ↦ ⟨F xs, rfl, hp⟩⟩

/-- Coordinate reindexing of a `(m + 3)`-ary `FODefOn` predicate along three appended arguments
and a parameter embedding `g : Fin m → Fin (m + k)`. -/
theorem FODefOn.snoc₃ {V : Type u} [Language.set.Structure V] {m k : ℕ}
    {P : (Fin (m + 3) → V) → Prop} (hP : FODefOn V P)
    (a b c : Fin (m + k)) (g : Fin m → Fin (m + k)) :
    FODefOn V (fun xs : Fin (m + k) → V ↦
      P (Fin.snoc (Fin.snoc (Fin.snoc (xs ∘ g) (xs a)) (xs b)) (xs c))) := by
  let f : Fin (m + 3) → Fin (m + k) := Fin.snoc (Fin.snoc (Fin.snoc g a) b) c
  refine (FODefOn.relabel f hP).congr fun xs ↦ iff_of_eq (congrArg P (funext fun i ↦ ?_))
  refine Fin.lastCases ?_ (fun j ↦ Fin.lastCases ?_ (fun r ↦ Fin.lastCases ?_ (fun q ↦ ?_) r) j) i
  · simp [f]
  · simp [f, Fin.snoc_castSucc]
  · simp [f, Fin.snoc_castSucc]
  · simp [f, Fin.snoc_castSucc]

/-! ### 1. Least inductive set $\omega^V$ and internal $\omega$-induction -/

section Transitive

variable {V : Type u} [Language.set.Structure V]

/-- `x : V` is *transitive* if every element of an element of `x` belongs to `x`. -/
def IsTransitiveSet (x : V) : Prop :=
  ∀ y : V, y ∈ₛ x → ∀ z : V, z ∈ₛ y → z ∈ₛ x

/-- Characterization of `IsTransitiveSet`. -/
theorem isTransitiveSet_iff {x : V} :
    IsTransitiveSet x ↔ ∀ y : V, y ∈ₛ x → ∀ z : V, z ∈ₛ y → z ∈ₛ x :=
  Iff.rfl

/-- Element-transitivity projection of `IsTransitiveSet`. -/
theorem IsTransitiveSet.mem_trans {x y z : V} (hx : IsTransitiveSet x)
    (hy : y ∈ₛ x) (hz : z ∈ₛ y) : z ∈ₛ x :=
  hx y hy z hz

/-- `emptySet hV` is a transitive set. -/
@[simp]
theorem isTransitiveSet_emptySet (hV : V ⊨ zfcMinusTheory) :
    IsTransitiveSet (emptySet hV) :=
  fun _ hy ↦ (not_setMem_emptySet hV _ hy).elim

end Transitive

/-- `IsTransitiveSet (xs i)` is `UniformFODef`. -/
theorem UniformFODef.isTransitiveSet {n : ℕ} (i : Fin n) :
    UniformFODef (fun V _ (_ : V ⊨ zfcMinusTheory) (xs : Fin n → V) ↦
      IsTransitiveSet (xs i)) :=
  (UniformFODef.bdAll i (UniformFODef.bdAll (Fin.last n)
    (UniformFODef.of_mem (Fin.last (n + 1)) i.castSucc.castSucc))).congr fun _ _ _ _ ↦ by
    simp only [Fin.snoc_last, Fin.snoc_castSucc, IsTransitiveSet]

section Omega

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- `J : V` is an *inductive set* if it contains `emptySet hV` and is closed under `succSet hV`. -/
def IsInductiveSet (J : V) : Prop :=
  emptySet hV ∈ₛ J ∧ ∀ y : V, y ∈ₛ J → succSet hV y ∈ₛ J

/-- Characterization of `IsInductiveSet`. -/
theorem isInductiveSet_iff {J : V} :
    IsInductiveSet hV J ↔ emptySet hV ∈ₛ J ∧ ∀ y : V, y ∈ₛ J → succSet hV y ∈ₛ J :=
  Iff.rfl

end Omega

/-- `IsInductiveSet hV (xs j)` is `UniformFODef`. -/
theorem UniformFODef.isInductiveSet {n : ℕ} (j : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ IsInductiveSet hV (xs j)) :=
  let h0 : UniformFODef (fun V _ hV (xs : Fin n → V) ↦ emptySet hV ∈ₛ xs j) :=
    (UniformFODef.letUnique₁ (fun _ _ hV _ ↦ emptySet hV)
      (UniformFODef.eq_emptySet (Fin.last n))
      (UniformFODef.of_mem (Fin.last n) j.castSucc)).congr fun _ _ _ _ ↦ by
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
  let hs : UniformFODef (fun V _ hV (xs : Fin n → V) ↦
      ∀ y : V, y ∈ₛ xs j → succSet hV y ∈ₛ xs j) :=
    (UniformFODef.bdAll j
      (UniformFODef.letUnique₁ (fun _ _ hV ys ↦ succSet hV (ys (Fin.last n)))
        (UniformFODef.eq_succSet (Fin.last (n + 1)) (Fin.last n).castSucc)
        (UniformFODef.of_mem (Fin.last (n + 1)) j.castSucc.castSucc))).congr fun _ _ _ _ ↦ by
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
  (h0.and hs).congr fun _ _ hV _ ↦ (isInductiveSet_iff hV).symm

section OmegaMain

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

private lemma infinity_isInductiveSet :
    IsInductiveSet hV (Classical.choose (exists_infinity_of_model hV)) := by
  have hI := Classical.choose_spec (exists_infinity_of_model hV)
  obtain ⟨e, heI, he⟩ := hI.1
  have he_eq : e = emptySet hV := ext_of_model hV fun z ↦ by
    simp only [not_setMem_emptySet, iff_false]; exact he z
  refine (isInductiveSet_iff hV).mpr ⟨he_eq ▸ heI, fun x hx ↦ ?_⟩
  obtain ⟨s, hsI, hs⟩ := hI.2 x hx
  have hs_eq : s = succSet hV x := ext_of_model hV fun z ↦ by
    simpa [setMem_succSet_iff] using hs z
  exact hs_eq ▸ hsI

/-- The least inductive set $\omega^V$ in `V ⊨ zfcMinusTheory`, defined via Separation on an
infinity witness `I` over inductive subsets in `𝒫(I)`. -/
noncomputable def omegaSet : V :=
  let I := Classical.choose (exists_infinity_of_model hV)
  FODefOn.sepSet hV
    (FODefOn.bdAll 0 (((UniformFODef.isInductiveSet (2 : Fin 3)).foDefOn V hV).imp
      (FODefOn.of_mem 1 2)))
    ![powersetSet hV I] I

private lemma mem_omegaSet_iff_powerset {x : V} :
    x ∈ₛ omegaSet hV ↔
      x ∈ₛ Classical.choose (exists_infinity_of_model hV) ∧
        ∀ J : V, J ∈ₛ powersetSet hV (Classical.choose (exists_infinity_of_model hV)) →
          IsInductiveSet hV J → x ∈ₛ J := by
  rw [omegaSet, FODefOn.setMem_sepSet_iff]
  rfl

/-- `emptySet hV` belongs to `omegaSet hV`. -/
@[simp]
theorem emptySet_mem_omegaSet : emptySet hV ∈ₛ omegaSet hV :=
  (mem_omegaSet_iff_powerset hV).mpr
    ⟨(infinity_isInductiveSet hV).1, fun _ _ hJ ↦ hJ.1⟩

/-- `omegaSet hV` is closed under `succSet hV`. -/
theorem succSet_mem_omegaSet {x : V} (hx : x ∈ₛ omegaSet hV) :
    succSet hV x ∈ₛ omegaSet hV := by
  rw [mem_omegaSet_iff_powerset] at hx ⊢
  exact ⟨(infinity_isInductiveSet hV).2 x hx.1, fun J hJp hJ ↦ hJ.2 x (hx.2 J hJp hJ)⟩

/-- `omegaSet hV` is an inductive set. -/
theorem isInductiveSet_omegaSet : IsInductiveSet hV (omegaSet hV) :=
  ⟨emptySet_mem_omegaSet hV, fun _ hx ↦ succSet_mem_omegaSet hV hx⟩

/-- `omegaSet hV` is contained in every inductive set `J : V`. -/
theorem omegaSet_subset_of_isInductiveSet {J : V} (hJ : IsInductiveSet hV J) :
    ∀ x : V, x ∈ₛ omegaSet hV → x ∈ₛ J := by
  let I := Classical.choose (exists_infinity_of_model hV)
  let K := interSet hV I J
  have hKp : K ∈ₛ powersetSet hV I := (setMem_powersetSet_iff hV).mpr fun w hw ↦
    ((setMem_interSet_iff hV).mp hw).1
  have hK : IsInductiveSet hV K :=
    ⟨(setMem_interSet_iff hV).mpr ⟨(infinity_isInductiveSet hV).1, hJ.1⟩,
     fun y hy ↦ let hy' := (setMem_interSet_iff hV).mp hy
       (setMem_interSet_iff hV).mpr ⟨(infinity_isInductiveSet hV).2 y hy'.1, hJ.2 y hy'.2⟩⟩
  intro x hx
  exact ((setMem_interSet_iff hV).mp (((mem_omegaSet_iff_powerset hV).mp hx).2 K hKp hK)).2

/-- Characterization of `x ∈ₛ omegaSet hV`: `x` belongs to every inductive set. -/
theorem mem_omegaSet_iff {x : V} :
    x ∈ₛ omegaSet hV ↔ ∀ J : V, IsInductiveSet hV J → x ∈ₛ J :=
  ⟨fun hx _ hJ ↦ omegaSet_subset_of_isInductiveSet hV hJ x hx,
   fun h ↦ h (omegaSet hV) (isInductiveSet_omegaSet hV)⟩

/-- Uniqueness of the least inductive set `omegaSet hV`. -/
theorem omegaSet_eq_of_isInductiveSet_min {w : V} (hw : IsInductiveSet hV w)
    (hmin : ∀ J : V, IsInductiveSet hV J → ∀ x : V, x ∈ₛ w → x ∈ₛ J) :
    w = omegaSet hV :=
  ext_of_model hV fun x ↦ ⟨fun hx ↦ hmin (omegaSet hV) (isInductiveSet_omegaSet hV) x hx,
    fun hx ↦ omegaSet_subset_of_isInductiveSet hV hw x hx⟩

/-- Parameterized internal $\omega$-induction for `FODefOn` predicates. -/
theorem omegaSet_induction {n : ℕ} {P : (Fin (n + 1) → V) → Prop} (hP : FODefOn V P)
    (ps : Fin n → V)
    (h0 : P (Fin.snoc ps (emptySet hV)))
    (hstep : ∀ k : V, k ∈ₛ omegaSet hV → P (Fin.snoc ps k) → P (Fin.snoc ps (succSet hV k))) :
    ∀ k : V, k ∈ₛ omegaSet hV → P (Fin.snoc ps k) := by
  let J := FODefOn.sepSet hV hP ps (omegaSet hV)
  have hJ : IsInductiveSet hV J :=
    ⟨(FODefOn.setMem_sepSet_iff (hV := hV)).mpr ⟨emptySet_mem_omegaSet hV, h0⟩,
     fun y hy ↦ let ⟨hyω, hyP⟩ := (FODefOn.setMem_sepSet_iff (hV := hV)).mp hy
       (FODefOn.setMem_sepSet_iff (hV := hV)).mpr ⟨succSet_mem_omegaSet hV hyω, hstep y hyω hyP⟩⟩
  intro k hk
  exact ((FODefOn.setMem_sepSet_iff (hV := hV)).mp
    (omegaSet_subset_of_isInductiveSet hV hJ k hk)).2

/-- Internal $\omega$-induction for unary `FODefOn` predicates without parameters. -/
theorem omegaSet_induction₀ (P : V → Prop)
    (hP : FODefOn V (fun xs : Fin 1 → V ↦ P (xs 0)))
    (h0 : P (emptySet hV))
    (hstep : ∀ k : V, k ∈ₛ omegaSet hV → P k → P (succSet hV k)) :
    ∀ k : V, k ∈ₛ omegaSet hV → P k := by
  have hsn (x : V) : Fin.snoc (α := fun _ ↦ V) Fin.elim0 x 0 = x := by
    rw [show (0 : Fin 1) = Fin.last 0 from rfl]
    exact Fin.snoc_last (α := fun _ ↦ V) x Fin.elim0
  have h := omegaSet_induction hV hP Fin.elim0 (by simpa only [hsn] using h0)
    (fun m hm ih ↦ by simpa only [hsn] using hstep m hm (by simpa only [hsn] using ih))
  intro k hk
  simpa only [hsn] using h k hk

/-- Internal $\omega$-induction with one fixed parameter `a`. -/
theorem omegaSet_induction₁ (P : V → V → Prop)
    (hP : FODefOn V (fun xs : Fin 2 → V ↦ P (xs 0) (xs 1))) (a : V)
    (h0 : P a (emptySet hV))
    (hstep : ∀ k : V, k ∈ₛ omegaSet hV → P a k → P a (succSet hV k)) :
    ∀ k : V, k ∈ₛ omegaSet hV → P a k := by
  have hsn0 (x : V) : Fin.snoc (α := fun _ ↦ V) ![a] x 0 = a := by
    rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl]
    exact Fin.snoc_castSucc (α := fun _ ↦ V) x ![a] 0
  have hsn1 (x : V) : Fin.snoc (α := fun _ ↦ V) ![a] x 1 = x := by
    rw [show (1 : Fin 2) = Fin.last 1 from rfl]
    exact Fin.snoc_last (α := fun _ ↦ V) x ![a]
  have h := omegaSet_induction hV hP ![a] (by simpa only [hsn0, hsn1] using h0)
    (fun m hm ih ↦ by
      simpa only [hsn0, hsn1] using hstep m hm (by simpa only [hsn0, hsn1] using ih))
  intro k hk
  simpa only [hsn0, hsn1] using h k hk

/-- Internal $\omega$-induction with two fixed parameters `a` and `b`. -/
theorem omegaSet_induction₂ (P : V → V → V → Prop)
    (hP : FODefOn V (fun xs : Fin 3 → V ↦ P (xs 0) (xs 1) (xs 2))) (a b : V)
    (h0 : P a b (emptySet hV))
    (hstep : ∀ k : V, k ∈ₛ omegaSet hV → P a b k → P a b (succSet hV k)) :
    ∀ k : V, k ∈ₛ omegaSet hV → P a b k := by
  have hsn0 (x : V) : Fin.snoc (α := fun _ ↦ V) ![a, b] x 0 = a := by
    rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl]
    exact Fin.snoc_castSucc (α := fun _ ↦ V) x ![a, b] 0
  have hsn1 (x : V) : Fin.snoc (α := fun _ ↦ V) ![a, b] x 1 = b := by
    rw [show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl]
    exact Fin.snoc_castSucc (α := fun _ ↦ V) x ![a, b] 1
  have hsn2 (x : V) : Fin.snoc (α := fun _ ↦ V) ![a, b] x 2 = x := by
    rw [show (2 : Fin 3) = Fin.last 2 from rfl]
    exact Fin.snoc_last (α := fun _ ↦ V) x ![a, b]
  have h := omegaSet_induction hV hP ![a, b] (by simpa only [hsn0, hsn1, hsn2] using h0)
    (fun m hm ih ↦ by
      simpa only [hsn0, hsn1, hsn2] using hstep m hm (by simpa only [hsn0, hsn1, hsn2] using ih))
  intro k hk
  simpa only [hsn0, hsn1, hsn2] using h k hk

end OmegaMain

/-- `xs i = omegaSet hV` is `UniformFODef`. -/
theorem UniformFODef.eq_omegaSet {n : ℕ} (i : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs i = omegaSet hV) :=
  let hmin : UniformFODef (fun V _ hV (xs : Fin n → V) ↦
      ∀ J : V, IsInductiveSet hV J → ∀ x : V, x ∈ₛ xs i → x ∈ₛ J) :=
    (UniformFODef.all ((UniformFODef.isInductiveSet (Fin.last n)).imp
      (UniformFODef.bdAll i.castSucc
        (UniformFODef.of_mem (Fin.last (n + 1)) (Fin.last n).castSucc)))).congr
      fun _ _ _ _ ↦ by simp only [Fin.snoc_last, Fin.snoc_castSucc]
  ((UniformFODef.isInductiveSet i).and hmin).congr fun _ _ hV _ ↦
    ⟨fun ⟨hw, h⟩ ↦ omegaSet_eq_of_isInductiveSet_min hV hw h,
     fun h ↦ h ▸ ⟨isInductiveSet_omegaSet hV,
       fun _ hJ _ hx ↦ omegaSet_subset_of_isInductiveSet hV hJ _ hx⟩⟩

/-- `xs i ∈ₛ omegaSet hV` is `UniformFODef`. -/
theorem UniformFODef.mem_omegaSet {n : ℕ} (i : Fin n) :
    UniformFODef (fun V _ hV (xs : Fin n → V) ↦ xs i ∈ₛ omegaSet hV) :=
  (UniformFODef.letUnique₁ (fun _ _ hV _ ↦ omegaSet hV)
    (UniformFODef.eq_omegaSet (Fin.last n))
    (UniformFODef.of_mem i.castSucc (Fin.last n))).congr fun _ _ _ _ ↦ by
    simp only [Fin.snoc_last, Fin.snoc_castSucc]

section OmegaProps

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- Every element of `omegaSet hV` is either `emptySet hV` or `succSet hV m` for some
`m ∈ₛ omegaSet hV`. -/
theorem omegaSet_zero_or_succ {n : V} (hn : n ∈ₛ omegaSet hV) :
    n = emptySet hV ∨ ∃ m : V, m ∈ₛ omegaSet hV ∧ n = succSet hV m := by
  have hP : FODefOn V (fun xs : Fin 1 → V ↦
      xs 0 = emptySet hV ∨ ∃ m : V, m ∈ₛ omegaSet hV ∧ xs 0 = succSet hV m) :=
    ((FODefOn.eq_emptySet hV 0).or
      (((UniformFODef.mem_omegaSet (1 : Fin 2)).foDefOn V hV).and
        (FODefOn.eq_succSet hV 0 1)).ex).congr fun _ ↦ Iff.rfl
  exact omegaSet_induction₀ hV
    (fun k ↦ k = emptySet hV ∨ ∃ m : V, m ∈ₛ omegaSet hV ∧ k = succSet hV m)
    hP (Or.inl rfl) (fun k hk _ ↦ Or.inr ⟨k, hk, rfl⟩) n hn

/-- Every element of `omegaSet hV` is a transitive set. -/
theorem mem_omegaSet_isTransitiveSet {n : V} (hn : n ∈ₛ omegaSet hV) : IsTransitiveSet n := by
  have hP : FODefOn V (fun xs : Fin 1 → V ↦ IsTransitiveSet (xs 0)) :=
    (UniformFODef.isTransitiveSet 0).foDefOn V hV
  exact omegaSet_induction₀ hV IsTransitiveSet hP
    (fun _ h ↦ (not_setMem_emptySet hV _ h).elim)
    (fun k _ ih y hy z hz ↦ by
      rcases (setMem_succSet_iff hV).mp hy with hyk | rfl
      · exact (setMem_succSet_iff hV).mpr (Or.inl (ih y hyk z hz))
      · exact (setMem_succSet_iff hV).mpr (Or.inl hz)) n hn

/-- `omegaSet hV` is a transitive set. -/
theorem isTransitiveSet_omegaSet : IsTransitiveSet (omegaSet hV) := by
  have hP : FODefOn V (fun xs : Fin 1 → V ↦ ∀ z : V, z ∈ₛ xs 0 → z ∈ₛ omegaSet hV) :=
    (FODefOn.bdAll 0 ((UniformFODef.mem_omegaSet (1 : Fin 2)).foDefOn V hV)).congr
      fun _ ↦ Iff.rfl
  intro x hx y hy
  exact omegaSet_induction₀ hV (fun a ↦ ∀ z : V, z ∈ₛ a → z ∈ₛ omegaSet hV) hP
    (fun _ h ↦ (not_setMem_emptySet hV _ h).elim)
    (fun k hk ih z hz ↦ ((setMem_succSet_iff hV).mp hz).elim (ih z) (fun h ↦ h ▸ hk)) x hx y hy

/-- No element of `omegaSet hV` belongs to itself. -/
theorem mem_omegaSet_notMem_self {n : V} (hn : n ∈ₛ omegaSet hV) : ¬ (n ∈ₛ n) := by
  have hP : FODefOn V (fun xs : Fin 1 → V ↦ ¬ (xs 0 ∈ₛ xs 0)) := (FODefOn.of_mem 0 0).not
  exact omegaSet_induction₀ hV (fun a ↦ ¬ (a ∈ₛ a)) hP (not_setMem_emptySet hV _)
    (fun k hk ih hself ↦ by
      rcases (setMem_succSet_iff hV).mp hself with hsk | heq
      · exact ih (mem_omegaSet_isTransitiveSet hV hk _ hsk _
          ((setMem_succSet_iff hV).mpr (Or.inr rfl)))
      · exact ih (heq ▸ hself)) n hn

private lemma succSet_mem_or_eq_of_mem_omegaSet {n k : V}
    (hk : k ∈ₛ omegaSet hV) (hnk : n ∈ₛ k) : succSet hV n ∈ₛ k ∨ succSet hV n = k := by
  have hP : FODefOn V (fun xs : Fin 2 → V ↦
      xs 0 ∈ₛ xs 1 → succSet hV (xs 0) ∈ₛ xs 1 ∨ succSet hV (xs 0) = xs 1) :=
    (FODefOn.of_mem 0 1).imp ((FODefOn.letUnique₁ (fun xs ↦ succSet hV (xs 0))
      (FODefOn.eq_succSet hV 2 0)
      ((FODefOn.of_mem 2 1).or (FODefOn.of_eq 2 1))).congr fun _ ↦ Iff.rfl)
  exact omegaSet_induction₁ hV (fun a b ↦ a ∈ₛ b → succSet hV a ∈ₛ b ∨ succSet hV a = b)
    hP n (fun h0 ↦ (not_setMem_emptySet hV _ h0).elim)
    (fun m _ ih hnm ↦ by
      rcases (setMem_succSet_iff hV).mp hnm with hm | rfl
      · exact (ih hm).elim (fun h ↦ Or.inl ((setMem_succSet_iff hV).mpr (Or.inl h)))
          (fun h ↦ Or.inl ((setMem_succSet_iff hV).mpr (Or.inr h)))
      · exact Or.inr rfl) k hk hnk

/-- Strict trichotomy of `∈ₛ` on `omegaSet hV`. -/
theorem mem_omegaSet_trichotomy {m n : V} (hm : m ∈ₛ omegaSet hV) (hn : n ∈ₛ omegaSet hV) :
    m ∈ₛ n ∨ m = n ∨ n ∈ₛ m := by
  have h0_le : ∀ a : V, a ∈ₛ omegaSet hV → emptySet hV ∈ₛ a ∨ a = emptySet hV := by
    have hP0 : FODefOn V (fun xs : Fin 1 → V ↦ emptySet hV ∈ₛ xs 0 ∨ xs 0 = emptySet hV) :=
      ((FODefOn.letUnique₁ (fun _ ↦ emptySet hV) (FODefOn.eq_emptySet hV 1)
        (FODefOn.of_mem 1 0)).congr fun _ ↦ Iff.rfl).or (FODefOn.eq_emptySet hV 0)
    exact omegaSet_induction₀ hV (fun a ↦ emptySet hV ∈ₛ a ∨ a = emptySet hV) hP0 (Or.inr rfl)
      (fun k _ ih ↦ Or.inl ((setMem_succSet_iff hV).mpr (ih.elim Or.inl (fun h ↦ Or.inr h.symm))))
  have hP : FODefOn V (fun xs : Fin 1 → V ↦
      ∀ a : V, a ∈ₛ omegaSet hV → a ∈ₛ xs 0 ∨ a = xs 0 ∨ xs 0 ∈ₛ a) :=
    (FODefOn.all (((UniformFODef.mem_omegaSet 1).foDefOn V hV).imp
      ((FODefOn.of_mem 1 0).or ((FODefOn.of_eq 1 0).or (FODefOn.of_mem 0 1))))).congr
      fun _ ↦ Iff.rfl
  exact omegaSet_induction₀ hV
    (fun b ↦ ∀ a : V, a ∈ₛ omegaSet hV → a ∈ₛ b ∨ a = b ∨ b ∈ₛ a) hP
    (fun a ha ↦ (h0_le a ha).elim (fun h ↦ Or.inr (Or.inr h)) (fun h ↦ Or.inr (Or.inl h)))
    (fun k _ ih a ha ↦ by
      rcases ih a ha with hak | rfl | hka
      · exact Or.inl ((setMem_succSet_iff hV).mpr (Or.inl hak))
      · exact Or.inl ((setMem_succSet_iff hV).mpr (Or.inr rfl))
      · rcases succSet_mem_or_eq_of_mem_omegaSet hV ha hka with hs | rfl
        · exact Or.inr (Or.inr hs)
        · exact Or.inr (Or.inl rfl)) n hn m hm

/-- Internal well-ordering of `omegaSet hV`: every nonempty internal subset `A ⊆ omegaSet hV`
has an `∈ₛ`-minimal element. -/
theorem exists_min_omegaSet {A : V} (hA : ∀ x : V, x ∈ₛ A → x ∈ₛ omegaSet hV)
    (hne : ∃ x : V, x ∈ₛ A) :
    ∃ m : V, m ∈ₛ A ∧ ∀ z : V, z ∈ₛ A → ¬ (z ∈ₛ m) := by
  by_contra hmin
  push Not at hmin
  have hP : FODefOn V (fun xs : Fin 2 → V ↦ ∀ m : V, m ∈ₛ xs 1 → ¬ (m ∈ₛ xs 0)) :=
    (FODefOn.bdAll 1 (FODefOn.of_mem 2 0).not).congr fun _ ↦ Iff.rfl
  have hnone := omegaSet_induction₁ hV (fun s b ↦ ∀ m : V, m ∈ₛ b → ¬ (m ∈ₛ s)) hP A
    (fun m hm ↦ (not_setMem_emptySet hV m hm).elim)
    (fun k _ ih m hm ↦ by
      rcases (setMem_succSet_iff hV).mp hm with hmk | rfl
      · exact ih m hmk
      · intro hmA
        obtain ⟨z, hzA, hzm⟩ := hmin m hmA
        exact ih z hzm hzA)
  obtain ⟨x, hxA⟩ := hne
  exact hnone (succSet hV x) (succSet_mem_omegaSet hV (hA x hxA))
    x ((setMem_succSet_iff hV).mpr (Or.inr rfl)) hxA

/-- Finite von Neumann numerals embedded from `ℕ` into `V ⊨ zfcMinusTheory`. -/
noncomputable def natEmbed : ℕ → V
  | 0 => emptySet hV
  | n + 1 => succSet hV (natEmbed n)

/-- `natEmbed hV 0` is `emptySet hV`. -/
@[simp]
theorem natEmbed_zero : natEmbed hV 0 = emptySet hV := rfl

/-- `natEmbed hV (n + 1)` is `succSet hV (natEmbed hV n)`. -/
@[simp]
theorem natEmbed_succ (n : ℕ) : natEmbed hV (n + 1) = succSet hV (natEmbed hV n) := rfl

/-- Every embedded natural number belongs to `omegaSet hV`. -/
theorem natEmbed_mem_omegaSet : ∀ n : ℕ, natEmbed hV n ∈ₛ omegaSet hV
  | 0 => emptySet_mem_omegaSet hV
  | n + 1 => succSet_mem_omegaSet hV (natEmbed_mem_omegaSet n)

/-- Membership characterization for `natEmbed hV n`. -/
theorem mem_natEmbed_iff : ∀ {n : ℕ} {z : V}, z ∈ₛ natEmbed hV n ↔ ∃ k < n, z = natEmbed hV k
  | 0, z => by
    simp only [natEmbed_zero, Nat.not_lt_zero, false_and, exists_false, iff_false]
    exact not_setMem_emptySet hV z
  | n + 1, z => by
    rw [natEmbed_succ, setMem_succSet_iff, mem_natEmbed_iff]
    constructor
    · rintro (⟨k, hk, rfl⟩ | rfl)
      · exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
      · exact ⟨n, Nat.lt_succ_self n, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact Or.inl ⟨k, hlt, rfl⟩
      · exact Or.inr rfl

/-- Injectivity of `natEmbed hV : ℕ → V` without ambient Foundation. -/
theorem natEmbed_injective : Function.Injective (natEmbed hV) := by
  have hne : ∀ m n : ℕ, m < n → natEmbed hV m ≠ natEmbed hV n := fun m n hmn heq ↦ by
    have hm : natEmbed hV m ∈ₛ natEmbed hV n := (mem_natEmbed_iff hV).mpr ⟨m, hmn, rfl⟩
    rw [← heq] at hm
    exact mem_omegaSet_notMem_self hV (natEmbed_mem_omegaSet hV m) hm
  intro m n h
  rcases lt_trichotomy m n with hlt | rfl | hgt
  · exact (hne m n hlt h).elim
  · rfl
  · exact (hne n m hgt h.symm).elim

end OmegaProps

/-! ### 2. Internal $\omega$-recursion and internal dependent choice -/

section OmegaRec

variable {V : Type u} [Language.set.Structure V] (hV : V ⊨ zfcMinusTheory)

/-- An internal `n`-step approximation `h` for `ω`-recursion along a `(m + 3)`-ary relation `P`
with parameters `ps : Fin m → V` and initial value `a₀`. -/
def IsOmegaApprox {m : ℕ} (P : (Fin (m + 3) → V) → Prop) (ps : Fin m → V)
    (a₀ n h : V) : Prop :=
  IsFn hV h ∧
    (∀ p : V, p ∈ₛ h → ∃ k y : V, k ∈ₛ succSet hV n ∧ p = kuratowskiPair hV k y) ∧
    (∀ k : V, k ∈ₛ succSet hV n → ∃ y : V, kuratowskiPair hV k y ∈ₛ h) ∧
    kuratowskiPair hV (emptySet hV) a₀ ∈ₛ h ∧
    ∀ k : V, k ∈ₛ n → ∃ y z : V,
      kuratowskiPair hV k y ∈ₛ h ∧ kuratowskiPair hV (succSet hV k) z ∈ₛ h ∧
      P (Fin.snoc (Fin.snoc (Fin.snoc ps k) y) z)

/-- Characterization of `IsOmegaApprox`. -/
theorem isOmegaApprox_iff {m : ℕ} {P : (Fin (m + 3) → V) → Prop} {ps : Fin m → V}
    {a₀ n h : V} :
    IsOmegaApprox hV P ps a₀ n h ↔
      IsFn hV h ∧
        (∀ p : V, p ∈ₛ h → ∃ k y : V, k ∈ₛ succSet hV n ∧ p = kuratowskiPair hV k y) ∧
        (∀ k : V, k ∈ₛ succSet hV n → ∃ y : V, kuratowskiPair hV k y ∈ₛ h) ∧
        kuratowskiPair hV (emptySet hV) a₀ ∈ₛ h ∧
        ∀ k : V, k ∈ₛ n → ∃ y z : V,
          kuratowskiPair hV k y ∈ₛ h ∧ kuratowskiPair hV (succSet hV k) z ∈ₛ h ∧
          P (Fin.snoc (Fin.snoc (Fin.snoc ps k) y) z) :=
  Iff.rfl

private lemma foDefOn_isOmegaApprox {m : ℕ} {P : (Fin (m + 3) → V) → Prop} (hP : FODefOn V P) :
    FODefOn V (fun xs : Fin (m + 3) → V ↦
      IsOmegaApprox hV P (fun i ↦ xs i.castSucc.castSucc.castSucc)
        (xs (Fin.last m).castSucc.castSucc) (xs (Fin.last (m + 1)).castSucc)
        (xs (Fin.last (m + 2)))) := by
  let a₀i : Fin (m + 3) := (Fin.last m).castSucc.castSucc
  let ni : Fin (m + 3) := (Fin.last (m + 1)).castSucc
  let hi : Fin (m + 3) := Fin.last (m + 2)
  have h1 : FODefOn V (fun xs : Fin (m + 3) → V ↦ IsFn hV (xs hi)) := FODefOn.isFn hV hi
  have h2 : FODefOn V (fun xs : Fin (m + 3) → V ↦
      ∀ p : V, p ∈ₛ xs hi → ∃ k y : V, k ∈ₛ succSet hV (xs ni) ∧ p = kuratowskiPair hV k y) :=
    (FODefOn.bdAll hi (FODefOn.letUnique₁ (fun ys ↦ succSet hV (ys ni.castSucc))
      (FODefOn.eq_succSet hV (Fin.last (m + 4)) ni.castSucc.castSucc)
      (FODefOn.bdEx (Fin.last (m + 4)) (FODefOn.ex (FODefOn.eq_kuratowskiPair hV
        (Fin.last (m + 3)).castSucc.castSucc.castSucc
        (Fin.last (m + 5)).castSucc (Fin.last (m + 6))))))).congr
      fun _ ↦ by
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ exists_and_left.symm
  have h3 : FODefOn V (fun xs : Fin (m + 3) → V ↦
      ∀ k : V, k ∈ₛ succSet hV (xs ni) → ∃ y : V, kuratowskiPair hV k y ∈ₛ xs hi) :=
    (FODefOn.letUnique₁ (fun xs ↦ succSet hV (xs ni))
      (FODefOn.eq_succSet hV (Fin.last (m + 3)) ni.castSucc)
      (FODefOn.bdAll (Fin.last (m + 3))
        (FODefOn.ex (FODefOn.mem_kuratowskiPair hV hi.castSucc.castSucc.castSucc
          (Fin.last (m + 4)).castSucc (Fin.last (m + 5)))))).congr
      fun _ ↦ by simp only [Fin.snoc_last, Fin.snoc_castSucc]
  have h4 : FODefOn V (fun xs : Fin (m + 3) → V ↦
      kuratowskiPair hV (emptySet hV) (xs a₀i) ∈ₛ xs hi) :=
    (FODefOn.letUnique₁ (fun _ ↦ emptySet hV) (FODefOn.eq_emptySet hV (Fin.last (m + 3)))
      (FODefOn.mem_kuratowskiPair hV hi.castSucc (Fin.last (m + 3)) a₀i.castSucc)).congr
      fun _ ↦ by simp only [Fin.snoc_last, Fin.snoc_castSucc]
  have h5P : FODefOn V (fun ys : Fin (m + 6) → V ↦
      P (Fin.snoc (Fin.snoc (Fin.snoc (ys ∘
        fun i : Fin m ↦ i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)
        (ys (Fin.last (m + 3)).castSucc.castSucc))
        (ys (Fin.last (m + 4)).castSucc))
        (ys (Fin.last (m + 5))))) :=
    FODefOn.snoc₃ (k := 6) hP (Fin.last (m + 3)).castSucc.castSucc (Fin.last (m + 4)).castSucc
      (Fin.last (m + 5))
      (fun i ↦ i.castSucc.castSucc.castSucc.castSucc.castSucc.castSucc)
  have h5 : FODefOn V (fun xs : Fin (m + 3) → V ↦
      ∀ k : V, k ∈ₛ xs ni → ∃ y z : V,
        kuratowskiPair hV k y ∈ₛ xs hi ∧ kuratowskiPair hV (succSet hV k) z ∈ₛ xs hi ∧
        P (Fin.snoc (Fin.snoc (Fin.snoc (fun i ↦ xs i.castSucc.castSucc.castSucc) k) y) z)) :=
    (FODefOn.bdAll ni (FODefOn.ex (FODefOn.ex
      ((FODefOn.mem_kuratowskiPair hV hi.castSucc.castSucc.castSucc
          (Fin.last (m + 3)).castSucc.castSucc (Fin.last (m + 4)).castSucc).and
        ((FODefOn.letUnique₁ (fun ys ↦ succSet hV (ys (Fin.last (m + 3)).castSucc.castSucc))
          (FODefOn.eq_succSet hV (Fin.last (m + 6)) (Fin.last (m + 3)).castSucc.castSucc.castSucc)
          (FODefOn.mem_kuratowskiPair hV hi.castSucc.castSucc.castSucc.castSucc
            (Fin.last (m + 6)) (Fin.last (m + 5)).castSucc)).and h5P))))).congr
      fun _ ↦ by
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact forall₂_congr fun _ _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
          and_congr_right fun _ ↦ and_congr_right fun _ ↦ iff_of_eq (by
            congr 1; congr 1; congr 1; congr 1; funext i
            simp only [Function.comp_apply, Fin.snoc_castSucc])
  exact (h1.and (h2.and (h3.and (h4.and h5)))).congr fun xs ↦ (isOmegaApprox_iff hV).symm

private lemma omegaApprox_agree {m : ℕ} {P : (Fin (m + 3) → V) → Prop}
    {ps : Fin m → V} {a₀ n₁ n₂ h₁ h₂ : V}
    (hF : ∀ k : V, k ∈ₛ omegaSet hV → ∀ y : V,
      ∃! z : V, P (Fin.snoc (Fin.snoc (Fin.snoc ps k) y) z))
    (hn₁ : n₁ ∈ₛ omegaSet hV) (hn₂ : n₂ ∈ₛ omegaSet hV)
    (hh₁ : IsOmegaApprox hV P ps a₀ n₁ h₁) (hh₂ : IsOmegaApprox hV P ps a₀ n₂ h₂) :
    ∀ k : V, k ∈ₛ omegaSet hV → ∀ y₁ y₂ : V,
      kuratowskiPair hV k y₁ ∈ₛ h₁ → kuratowskiPair hV k y₂ ∈ₛ h₂ → y₁ = y₂ := by
  have hQ : FODefOn V (fun xs : Fin 3 → V ↦
      ∀ y₁ y₂ : V, kuratowskiPair hV (xs 2) y₁ ∈ₛ xs 0 →
        kuratowskiPair hV (xs 2) y₂ ∈ₛ xs 1 → y₁ = y₂) :=
    (FODefOn.all (FODefOn.all
      ((FODefOn.mem_kuratowskiPair hV 0 2 3).imp
        ((FODefOn.mem_kuratowskiPair hV 1 2 4).imp (FODefOn.of_eq 3 4))))).congr fun _ ↦ Iff.rfl
  exact omegaSet_induction₂ hV
    (fun s₁ s₂ k ↦ ∀ y₁ y₂ : V, kuratowskiPair hV k y₁ ∈ₛ s₁ → kuratowskiPair hV k y₂ ∈ₛ s₂ →
      y₁ = y₂) hQ h₁ h₂
    (fun y₁ y₂ hy₁ hy₂ ↦ (hh₁.1.2 _ _ _ hy₁ hh₁.2.2.2.1).trans
      (hh₂.1.2 _ _ _ hy₂ hh₂.2.2.2.1).symm)
    (fun k hk ih z₁ z₂ hz₁ hz₂ ↦ by
      obtain ⟨k₁, y₁', hk₁s, hpeq₁⟩ := hh₁.2.1 _ hz₁
      obtain ⟨hk₁_eq, _⟩ := (kuratowskiPair_inj hV).mp hpeq₁
      have hkn₁ : k ∈ₛ n₁ := by
        rcases (setMem_succSet_iff hV).mp (hk₁_eq ▸ hk₁s) with hlt | heq
        · exact mem_omegaSet_isTransitiveSet hV hn₁ _ hlt _
            ((setMem_succSet_iff hV).mpr (Or.inr rfl))
        · exact heq ▸ (setMem_succSet_iff hV).mpr (Or.inr rfl)
      obtain ⟨k₂, y₂', hk₂s, hpeq₂⟩ := hh₂.2.1 _ hz₂
      obtain ⟨hk₂_eq, _⟩ := (kuratowskiPair_inj hV).mp hpeq₂
      have hkn₂ : k ∈ₛ n₂ := by
        rcases (setMem_succSet_iff hV).mp (hk₂_eq ▸ hk₂s) with hlt | heq
        · exact mem_omegaSet_isTransitiveSet hV hn₂ _ hlt _
            ((setMem_succSet_iff hV).mpr (Or.inr rfl))
        · exact heq ▸ (setMem_succSet_iff hV).mpr (Or.inr rfl)
      obtain ⟨u₁, v₁, hu₁, hv₁, hP₁⟩ := hh₁.2.2.2.2 k hkn₁
      obtain ⟨u₂, v₂, hu₂, hv₂, hP₂⟩ := hh₂.2.2.2.2 k hkn₂
      have hu_eq : u₁ = u₂ := ih u₁ u₂ hu₁ hu₂
      have hv₁_eq : v₁ = z₁ := hh₁.1.2 _ _ _ hv₁ hz₁
      have hv₂_eq : v₂ = z₂ := hh₂.1.2 _ _ _ hv₂ hz₂
      exact hv₁_eq ▸ hv₂_eq ▸ (hF k hk u₁).unique hP₁ (hu_eq ▸ hP₂))

private lemma exists_omegaApprox {m : ℕ} {P : (Fin (m + 3) → V) → Prop} (hP : FODefOn V P)
    (ps : Fin m → V) (a₀ : V)
    (hF : ∀ k : V, k ∈ₛ omegaSet hV → ∀ y : V,
      ∃! z : V, P (Fin.snoc (Fin.snoc (Fin.snoc ps k) y) z)) :
    ∀ n : V, n ∈ₛ omegaSet hV → ∃ h : V, IsOmegaApprox hV P ps a₀ n h := by
  have hQ : FODefOn V (fun xs : Fin (m + 2) → V ↦
      ∃ h : V, IsOmegaApprox hV P (fun i ↦ xs i.castSucc.castSucc)
        (xs (Fin.last m).castSucc) (xs (Fin.last (m + 1))) h) :=
    (foDefOn_isOmegaApprox hV hP).ex.congr fun _ ↦
      exists_congr fun _ ↦ iff_of_eq (by simp only [Fin.snoc_last, Fin.snoc_castSucc])
  have h := omegaSet_induction hV hQ (Fin.snoc ps a₀) ?_ ?_
  · intro n hn
    simpa only [Fin.snoc_last, Fin.snoc_castSucc] using h n hn
  · simp only [Fin.snoc_last, Fin.snoc_castSucc]
    refine ⟨singletonSet hV (kuratowskiPair hV (emptySet hV) a₀),
      ⟨⟨fun p hp ↦ ?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
    · exact ⟨emptySet hV, a₀, (setMem_singletonSet_iff hV).mp hp⟩
    · intro x y₁ y₂ h1 h2
      have e1 := (kuratowskiPair_inj hV).mp ((setMem_singletonSet_iff hV).mp h1)
      have e2 := (kuratowskiPair_inj hV).mp ((setMem_singletonSet_iff hV).mp h2)
      exact e1.2.trans e2.2.symm
    · intro p hp
      exact ⟨emptySet hV, a₀, (setMem_succSet_iff hV).mpr (Or.inr rfl),
        (setMem_singletonSet_iff hV).mp hp⟩
    · intro k hk
      rcases (setMem_succSet_iff hV).mp hk with hk0 | rfl
      · exact (not_setMem_emptySet hV k hk0).elim
      · exact ⟨a₀, (setMem_singletonSet_iff hV).mpr rfl⟩
    · exact (setMem_singletonSet_iff hV).mpr rfl
    · intro k hk
      exact (not_setMem_emptySet hV k hk).elim
  · intro n hn ih
    simp only [Fin.snoc_last, Fin.snoc_castSucc] at ih ⊢
    obtain ⟨h, hh⟩ := ih
    obtain ⟨y, hy⟩ := hh.2.2.1 n ((setMem_succSet_iff hV).mpr (Or.inr rfl))
    obtain ⟨z, hz, _⟩ := hF n hn y
    have hsn_not_self : ¬ (succSet hV n ∈ₛ succSet hV n) :=
      mem_omegaSet_notMem_self hV (succSet_mem_omegaSet hV hn)
    let h' := insertSet hV (kuratowskiPair hV (succSet hV n) z) h
    have hnot_h : ∀ w : V, ¬ (kuratowskiPair hV (succSet hV n) w ∈ₛ h) := fun w hw ↦ by
      obtain ⟨k, _, hks, heq⟩ := hh.2.1 _ hw
      exact hsn_not_self (((kuratowskiPair_inj hV).mp heq).1 ▸ hks)
    refine ⟨h', ⟨⟨fun p hp ↦ ?_, fun x y₁ y₂ h1 h2 ↦ ?_⟩, ?_, ?_, ?_, ?_⟩⟩
    · rcases (setMem_insertSet_iff hV).mp hp with rfl | hph
      · exact ⟨succSet hV n, z, rfl⟩
      · obtain ⟨k, u, -, rfl⟩ := hh.2.1 p hph; exact ⟨k, u, rfl⟩
    · rcases (setMem_insertSet_iff hV).mp h1 with h1' | h1' <;>
        rcases (setMem_insertSet_iff hV).mp h2 with h2' | h2'
      · exact ((kuratowskiPair_inj hV).mp h1').2.trans ((kuratowskiPair_inj hV).mp h2').2.symm
      · obtain ⟨hx, -⟩ := (kuratowskiPair_inj hV).mp h1'
        exact (hnot_h y₂ (hx ▸ h2')).elim
      · obtain ⟨hx, -⟩ := (kuratowskiPair_inj hV).mp h2'
        exact (hnot_h y₁ (hx ▸ h1')).elim
      · exact hh.1.2 x y₁ y₂ h1' h2'
    · intro p hp
      rcases (setMem_insertSet_iff hV).mp hp with rfl | hph
      · exact ⟨succSet hV n, z, (setMem_succSet_iff hV).mpr (Or.inr rfl), rfl⟩
      · obtain ⟨k, u, hks, rfl⟩ := hh.2.1 p hph
        exact ⟨k, u, (setMem_succSet_iff hV).mpr (Or.inl hks), rfl⟩
    · intro k hk
      rcases (setMem_succSet_iff hV).mp hk with hkn | rfl
      · obtain ⟨u, hu⟩ := hh.2.2.1 k hkn
        exact ⟨u, (setMem_insertSet_iff hV).mpr (Or.inr hu)⟩
      · exact ⟨z, (setMem_insertSet_iff hV).mpr (Or.inl rfl)⟩
    · exact (setMem_insertSet_iff hV).mpr (Or.inr hh.2.2.2.1)
    · intro k hk
      rcases (setMem_succSet_iff hV).mp hk with hkn | rfl
      · obtain ⟨u, v, hu, hv, hPuv⟩ := hh.2.2.2.2 k hkn
        exact ⟨u, v, (setMem_insertSet_iff hV).mpr (Or.inr hu),
          (setMem_insertSet_iff hV).mpr (Or.inr hv), hPuv⟩
      · exact ⟨y, z, (setMem_insertSet_iff hV).mpr (Or.inr hy),
          (setMem_insertSet_iff hV).mpr (Or.inl rfl), hz⟩

/-- Internal $\omega$-recursion for any first-order definable functional relation `P`: there exists
a unique internal function `f` on `omegaSet hV` with `f(0) = a₀` and `P (ps, n, f(n), f(S(n)))`
for all `n ∈ₛ omegaSet hV`. -/
theorem exists_omegaSeq_of_formula {m : ℕ} {P : (Fin (m + 3) → V) → Prop}
    (hP : FODefOn V P) (ps : Fin m → V) (a₀ : V)
    (hF : ∀ k : V, k ∈ₛ omegaSet hV → ∀ y : V,
      ∃! z : V, P (Fin.snoc (Fin.snoc (Fin.snoc ps k) y) z)) :
    ∃! f : V, IsFn hV f ∧
      (∀ p : V, p ∈ₛ f → ∃ k y : V, k ∈ₛ omegaSet hV ∧ p = kuratowskiPair hV k y) ∧
      (∀ k : V, k ∈ₛ omegaSet hV → ∃ y : V, kuratowskiPair hV k y ∈ₛ f) ∧
      fnApp hV f (emptySet hV) = a₀ ∧
      ∀ k : V, k ∈ₛ omegaSet hV →
        P (Fin.snoc (Fin.snoc (Fin.snoc ps k) (fnApp hV f k)) (fnApp hV f (succSet hV k))) := by
  have huniq : ∀ n : V, n ∈ₛ omegaSet hV → ∀ h₁ h₂ : V,
      IsOmegaApprox hV P ps a₀ n h₁ → IsOmegaApprox hV P ps a₀ n h₂ → h₁ = h₂ := by
    intro n hn h₁ h₂ hh₁ hh₂
    refine ext_of_model hV fun p ↦ ⟨fun hp₁ ↦ ?_, fun hp₂ ↦ ?_⟩
    · obtain ⟨k, y₁, hks, rfl⟩ := hh₁.2.1 p hp₁
      obtain ⟨y₂, hy₂⟩ := hh₂.2.2.1 k hks
      have hkω : k ∈ₛ omegaSet hV :=
        isTransitiveSet_omegaSet hV _ (succSet_mem_omegaSet hV hn) _ hks
      exact (omegaApprox_agree hV hF hn hn hh₁ hh₂ k hkω y₁ y₂ hp₁ hy₂) ▸ hy₂
    · obtain ⟨k, y₂, hks, rfl⟩ := hh₂.2.1 p hp₂
      obtain ⟨y₁, hy₁⟩ := hh₁.2.2.1 k hks
      have hkω : k ∈ₛ omegaSet hV :=
        isTransitiveSet_omegaSet hV _ (succSet_mem_omegaSet hV hn) _ hks
      exact (omegaApprox_agree hV hF hn hn hh₁ hh₂ k hkω y₁ y₂ hy₁ hp₂) ▸ hy₁
  let H := FODefOn.imageSet hV (foDefOn_isOmegaApprox hV hP) (Fin.snoc ps a₀) (omegaSet hV)
    (fun n hn h₁ h₂ hh₁ hh₂ ↦
      huniq n hn h₁ h₂ (by simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hh₁)
        (by simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hh₂))
  let f := sUnionSet hV H
  have hf_mem : ∀ p : V, p ∈ₛ f ↔
      ∃ n h : V, n ∈ₛ omegaSet hV ∧ IsOmegaApprox hV P ps a₀ n h ∧ p ∈ₛ h := fun p ↦ by
    rw [setMem_sUnionSet_iff]
    refine ⟨fun ⟨h, hhH, hph⟩ ↦ ?_, fun ⟨n, h, hnω, hh, hph⟩ ↦ ?_⟩
    · obtain ⟨n, hnω, hh⟩ := (FODefOn.setMem_imageSet_iff (hV := hV)).mp hhH
      simp only [Fin.snoc_last, Fin.snoc_castSucc] at hh
      exact ⟨n, h, hnω, hh, hph⟩
    · refine ⟨h, (FODefOn.setMem_imageSet_iff (hV := hV)).mpr ⟨n, hnω, ?_⟩, hph⟩
      simpa only [Fin.snoc_last, Fin.snoc_castSucc] using hh
  have hf_fn : IsFn hV f := by
    refine (isFn_iff hV).mpr ⟨fun p hp ↦ ?_, fun k y₁ y₂ hy₁ hy₂ ↦ ?_⟩
    · obtain ⟨_, h, -, hh, hph⟩ := (hf_mem p).mp hp
      obtain ⟨k, y, -, heq⟩ := hh.2.1 p hph; exact ⟨k, y, heq⟩
    · obtain ⟨n₁, h₁, hn₁, hh₁, hp₁⟩ := (hf_mem _).mp hy₁
      obtain ⟨n₂, h₂, hn₂, hh₂, hp₂⟩ := (hf_mem _).mp hy₂
      obtain ⟨k', _, hks, heq⟩ := hh₁.2.1 _ hp₁
      have hkω : k ∈ₛ omegaSet hV :=
        ((kuratowskiPair_inj hV).mp heq).1 ▸
          isTransitiveSet_omegaSet hV _ (succSet_mem_omegaSet hV hn₁) _ hks
      exact omegaApprox_agree hV hF hn₁ hn₂ hh₁ hh₂ k hkω y₁ y₂ hp₁ hp₂
  have hf_dom : ∀ p : V, p ∈ₛ f → ∃ k y : V, k ∈ₛ omegaSet hV ∧ p = kuratowskiPair hV k y := by
    intro p hp
    obtain ⟨n, h, hnω, hh, hph⟩ := (hf_mem p).mp hp
    obtain ⟨k, y, hks, heq⟩ := hh.2.1 p hph
    exact ⟨k, y, isTransitiveSet_omegaSet hV _ (succSet_mem_omegaSet hV hnω) _ hks, heq⟩
  have hf_tot : ∀ k : V, k ∈ₛ omegaSet hV → ∃ y : V, kuratowskiPair hV k y ∈ₛ f := by
    intro k hkω
    obtain ⟨h, hh⟩ := exists_omegaApprox hV hP ps a₀ hF k hkω
    obtain ⟨y, hy⟩ := hh.2.2.1 k ((setMem_succSet_iff hV).mpr (Or.inr rfl))
    exact ⟨y, (hf_mem _).mpr ⟨k, h, hkω, hh, hy⟩⟩
  have hf_0 : fnApp hV f (emptySet hV) = a₀ := by
    obtain ⟨h₀, hh₀⟩ := exists_omegaApprox hV hP ps a₀ hF (emptySet hV) (emptySet_mem_omegaSet hV)
    exact fnApp_eq_of_mem hV hf_fn
      ((hf_mem _).mpr ⟨emptySet hV, h₀, emptySet_mem_omegaSet hV, hh₀, hh₀.2.2.2.1⟩)
  have hf_step : ∀ k : V, k ∈ₛ omegaSet hV →
      P (Fin.snoc (Fin.snoc (Fin.snoc ps k) (fnApp hV f k)) (fnApp hV f (succSet hV k))) := by
    intro k hkω
    have hskω : succSet hV k ∈ₛ omegaSet hV := succSet_mem_omegaSet hV hkω
    obtain ⟨hs, hhs⟩ := exists_omegaApprox hV hP ps a₀ hF (succSet hV k) hskω
    obtain ⟨y, z, hy, hz, hP⟩ := hhs.2.2.2.2 k ((setMem_succSet_iff hV).mpr (Or.inr rfl))
    have hy_eq : fnApp hV f k = y :=
      fnApp_eq_of_mem hV hf_fn ((hf_mem _).mpr ⟨succSet hV k, hs, hskω, hhs, hy⟩)
    have hz_eq : fnApp hV f (succSet hV k) = z :=
      fnApp_eq_of_mem hV hf_fn ((hf_mem _).mpr ⟨succSet hV k, hs, hskω, hhs, hz⟩)
    rw [hy_eq, hz_eq]; exact hP
  refine ⟨f, ⟨hf_fn, hf_dom, hf_tot, hf_0, hf_step⟩, fun g hg ↦ ?_⟩
  have hQ : FODefOn V (fun xs : Fin 3 → V ↦
      ∀ y₁ y₂ : V, kuratowskiPair hV (xs 2) y₁ ∈ₛ xs 0 →
        kuratowskiPair hV (xs 2) y₂ ∈ₛ xs 1 → y₁ = y₂) :=
    (FODefOn.all (FODefOn.all
      ((FODefOn.mem_kuratowskiPair hV 0 2 3).imp
        ((FODefOn.mem_kuratowskiPair hV 1 2 4).imp (FODefOn.of_eq 3 4))))).congr fun _ ↦ Iff.rfl
  have hagree := omegaSet_induction₂ hV
    (fun s₁ s₂ k ↦ ∀ y₁ y₂ : V, kuratowskiPair hV k y₁ ∈ₛ s₁ → kuratowskiPair hV k y₂ ∈ₛ s₂ →
      y₁ = y₂) hQ g f
    (fun y₁ y₂ hy₁ hy₂ ↦ by
      rw [← fnApp_eq_of_mem hV hg.1 hy₁, ← fnApp_eq_of_mem hV hf_fn hy₂, hg.2.2.2.1, hf_0])
    (fun k hk ih z₁ z₂ hz₁ hz₂ ↦ by
      obtain ⟨yg, hyg⟩ := hg.2.2.1 k hk
      obtain ⟨yf, hyf⟩ := hf_tot k hk
      have hy_eq : fnApp hV g k = fnApp hV f k :=
        (fnApp_eq_of_mem hV hg.1 hyg).trans
          ((ih _ _ hyg hyf).trans (fnApp_eq_of_mem hV hf_fn hyf).symm)
      have hz₁_eq : z₁ = fnApp hV g (succSet hV k) := (fnApp_eq_of_mem hV hg.1 hz₁).symm
      have hz₂_eq : z₂ = fnApp hV f (succSet hV k) := (fnApp_eq_of_mem hV hf_fn hz₂).symm
      rw [hz₁_eq, hz₂_eq]
      exact (hF k hk (fnApp hV f k)).unique (hy_eq ▸ hg.2.2.2.2 k hk) (hf_step k hk))
  refine ext_of_model hV fun p ↦ ⟨fun hpg ↦ ?_, fun hpf ↦ ?_⟩
  · obtain ⟨k, y₁, hkω, rfl⟩ := hg.2.1 p hpg
    obtain ⟨y₂, hy₂⟩ := hf_tot k hkω
    exact (hagree k hkω y₁ y₂ hpg hy₂) ▸ hy₂
  · obtain ⟨k, y₂, hkω, rfl⟩ := hf_dom p hpf
    obtain ⟨y₁, hy₁⟩ := hg.2.2.1 k hkω
    exact (hagree k hkω y₁ y₂ hy₁ hpf) ▸ hy₁

/-- Internal set-map $\omega$-recursion: given `a₀ ∈ₛ A` and an internal total map
`g : omegaSet hV × A → A`, there exists a unique internal total map `f : omegaSet hV → A` with
`f(0) = a₀` and `f(S(n)) = g(n, f(n))` for all `n ∈ₛ omegaSet hV`. -/
theorem exists_omegaSeq_of_map {A a₀ g : V} (ha₀ : a₀ ∈ₛ A)
    (hg : IsMapInto hV g (cartProd hV (omegaSet hV) A) A) :
    ∃! f : V, IsMapInto hV f (omegaSet hV) A ∧
      fnApp hV f (emptySet hV) = a₀ ∧
      ∀ n : V, n ∈ₛ omegaSet hV →
        fnApp hV f (succSet hV n) = fnApp hV g (kuratowskiPair hV n (fnApp hV f n)) := by
  let Q : (Fin 6 → V) → Prop := fun xs ↦
    (xs 4 ∈ₛ xs 0 ∧ kuratowskiPair hV (kuratowskiPair hV (xs 3) (xs 4)) (xs 5) ∈ₛ xs 2) ∨
      (¬ (xs 4 ∈ₛ xs 0) ∧ xs 5 = xs 1)
  have hQ : FODefOn V Q :=
    ((FODefOn.of_mem 4 0).and
      ((FODefOn.letUnique₁ (fun xs ↦ kuratowskiPair hV (kuratowskiPair hV (xs 3) (xs 4)) (xs 5))
        (FODefOn.eq_triple hV 6 3 4 5) (FODefOn.of_mem 6 2)).congr fun _ ↦ Iff.rfl)).or
      ((FODefOn.of_mem 4 0).not.and (FODefOn.of_eq 5 1))
  have hF : ∀ n : V, n ∈ₛ omegaSet hV → ∀ y : V,
      ∃! z : V, Q (Fin.snoc (Fin.snoc (Fin.snoc ![A, a₀, g] n) y) z) := by
    intro n hn y
    by_cases hy : y ∈ₛ A
    · have hp : kuratowskiPair hV n y ∈ₛ cartProd hV (omegaSet hV) A :=
        (setMem_cartProd_iff hV).mpr ⟨n, y, hn, hy, rfl⟩
      obtain ⟨z, hz, hzu⟩ := ((isMapInto_iff hV).mp hg).2 _ hp
      refine ⟨z, Or.inl ⟨hy, hz⟩, fun z' hz' ↦ ?_⟩
      rcases hz' with ⟨-, hz'⟩ | ⟨hny, -⟩
      · exact hzu z' hz'
      · exact (hny hy).elim
    · refine ⟨a₀, Or.inr ⟨hy, rfl⟩, fun z' hz' ↦ ?_⟩
      change (y ∈ₛ A ∧ _) ∨ (¬ (y ∈ₛ A) ∧ z' = a₀) at hz'
      rcases hz' with ⟨hy', -⟩ | ⟨-, hz'⟩
      · exact (hy hy').elim
      · exact hz'
  obtain ⟨f, ⟨hf_fn, hf_dom, hf_tot, hf_0, hf_step⟩, hf_uniq⟩ :=
    exists_omegaSeq_of_formula hV hQ ![A, a₀, g] a₀ hF
  have hf_inA : ∀ n : V, n ∈ₛ omegaSet hV → fnApp hV f n ∈ₛ A := by
    have hQA : FODefOn V (fun xs : Fin 3 → V ↦
        ∃ y : V, kuratowskiPair hV (xs 2) y ∈ₛ xs 1 ∧ y ∈ₛ xs 0) :=
      (FODefOn.ex ((FODefOn.mem_kuratowskiPair hV 1 2 3).and (FODefOn.of_mem 3 0))).congr
        fun _ ↦ Iff.rfl
    have h0mem : kuratowskiPair hV (emptySet hV) a₀ ∈ₛ f := by
      obtain ⟨y, hy⟩ := hf_tot (emptySet hV) (emptySet_mem_omegaSet hV)
      rwa [← fnApp_eq_of_mem hV hf_fn hy, hf_0] at hy
    have hind := omegaSet_induction₂ hV
      (fun a s k ↦ ∃ y : V, kuratowskiPair hV k y ∈ₛ s ∧ y ∈ₛ a) hQA A f ⟨a₀, h0mem, ha₀⟩
      (fun n hn ih ↦ by
        obtain ⟨y, hy, hyA⟩ := ih
        have hy_eq : fnApp hV f n = y := fnApp_eq_of_mem hV hf_fn hy
        rcases hf_step n hn with ⟨-, hmem⟩ | ⟨hnA, -⟩
        · have hp : kuratowskiPair hV n (fnApp hV f n) ∈ₛ cartProd hV (omegaSet hV) A :=
            (setMem_cartProd_iff hV).mpr ⟨n, fnApp hV f n, hn, hy_eq ▸ hyA, rfl⟩
          obtain ⟨z, hz, -, hzA, heq⟩ := ((isMapInto_iff hV).mp hg).1 _ hmem
          obtain ⟨-, rfl⟩ := (kuratowskiPair_inj hV).mp heq
          obtain ⟨z', hz'⟩ := hf_tot (succSet hV n) (succSet_mem_omegaSet hV hn)
          rw [← fnApp_eq_of_mem hV hf_fn hz'] at hz'
          exact ⟨fnApp hV f (succSet hV n), hz', hzA⟩
        · exact (hnA (hy_eq ▸ hyA)).elim)
    intro n hn
    obtain ⟨y, hy, hyA⟩ := hind n hn
    rwa [fnApp_eq_of_mem hV hf_fn hy]
  have hf_map : IsMapInto hV f (omegaSet hV) A := by
    refine (isMapInto_iff hV).mpr ⟨fun p hp ↦ ?_, fun k hk ↦ ?_⟩
    · obtain ⟨k, y, hkω, rfl⟩ := hf_dom p hp
      exact ⟨k, y, hkω, (fnApp_eq_of_mem hV hf_fn hp) ▸ hf_inA k hkω, rfl⟩
    · obtain ⟨y, hy⟩ := hf_tot k hk
      exact ⟨y, hy, fun y' hy' ↦ hf_fn.2 k y' y hy' hy⟩
  have hf_eq : ∀ n : V, n ∈ₛ omegaSet hV →
      fnApp hV f (succSet hV n) = fnApp hV g (kuratowskiPair hV n (fnApp hV f n)) := by
    intro n hn
    rcases hf_step n hn with ⟨-, hmem⟩ | ⟨hnA, -⟩
    · exact (fnApp_eq_of_mem hV (isMapInto_isFn hV hg) hmem).symm
    · exact (hnA (hf_inA n hn)).elim
  refine ⟨f, ⟨hf_map, hf_0, hf_eq⟩, fun f' ⟨hf'_map, hf'_0, hf'_eq⟩ ↦ hf_uniq f' ?_⟩
  refine ⟨isMapInto_isFn hV hf'_map, fun p hp ↦ ?_, fun k hk ↦ ?_, hf'_0, fun k hk ↦ ?_⟩
  · obtain ⟨k, y, hkω, -, rfl⟩ := ((isMapInto_iff hV).mp hf'_map).1 p hp
    exact ⟨k, y, hkω, rfl⟩
  · obtain ⟨y, hy, -⟩ := ((isMapInto_iff hV).mp hf'_map).2 k hk
    exact ⟨y, hy⟩
  · have hmemA := (fnApp_mem_of_isMapInto hV hf'_map hk).2
    have hp : kuratowskiPair hV k (fnApp hV f' k) ∈ₛ cartProd hV (omegaSet hV) A :=
      (setMem_cartProd_iff hV).mpr ⟨k, fnApp hV f' k, hk, hmemA, rfl⟩
    exact Or.inl ⟨hmemA, (hf'_eq k hk) ▸ (fnApp_mem_of_isMapInto hV hg hp).1⟩

/-- Internal Dependent Choice: given `a₀ ∈ₛ A` and a serial internal relation `R` on `A`, there
exists an internal total map `f : omegaSet hV → A` with `f(0) = a₀` and `(f(n), f(S(n))) ∈ₛ R`
for all `n ∈ₛ omegaSet hV`. -/
theorem exists_omega_chain_of_total {A a₀ R : V} (ha₀ : a₀ ∈ₛ A)
    (hR : ∀ x : V, x ∈ₛ A → ∃ y : V, y ∈ₛ A ∧ kuratowskiPair hV x y ∈ₛ R) :
    ∃ f : V, IsMapInto hV f (omegaSet hV) A ∧
      fnApp hV f (emptySet hV) = a₀ ∧
      ∀ n : V, n ∈ₛ omegaSet hV →
        kuratowskiPair hV (fnApp hV f n) (fnApp hV f (succSet hV n)) ∈ₛ R := by
  have hC_def : FODefOn V (fun xs : Fin 3 → V ↦
      ∃ x : V, x ∈ₛ xs 0 ∧
        ∀ w : V, w ∈ₛ xs 2 ↔ w ∈ₛ xs 0 ∧ kuratowskiPair hV x w ∈ₛ xs 1) :=
    FODefOn.ex ((FODefOn.of_mem 3 0).and (FODefOn.all
      ((FODefOn.of_mem 4 2).iff
        ((FODefOn.of_mem 4 0).and (FODefOn.mem_kuratowskiPair hV 1 3 4)))))
  let C := FODefOn.sepSet hV hC_def ![A, R] (powersetSet hV A)
  have hC_mem : ∀ S : V, S ∈ₛ C ↔
      S ∈ₛ powersetSet hV A ∧
        ∃ x : V, x ∈ₛ A ∧ ∀ w : V, w ∈ₛ S ↔ w ∈ₛ A ∧ kuratowskiPair hV x w ∈ₛ R := by
    intro S
    rw [FODefOn.setMem_sepSet_iff]
    exact Iff.rfl
  have hC_ne : ∀ S : V, S ∈ₛ C → ∃ z : V, z ∈ₛ S := by
    intro S hSC
    obtain ⟨-, x, hxA, hSw⟩ := (hC_mem S).mp hSC
    obtain ⟨y, hyA, hxy⟩ := hR x hxA
    exact ⟨y, (hSw y).mpr ⟨hyA, hxy⟩⟩
  obtain ⟨c, hc1, hc2, hc3⟩ := exists_choice_of_model hV C hC_ne
  let Q : (Fin 7 → V) → Prop := fun xs ↦
    (xs 5 ∈ₛ xs 0 ∧ ∃ S : V,
      (∀ w : V, w ∈ₛ S ↔ w ∈ₛ xs 0 ∧ kuratowskiPair hV (xs 5) w ∈ₛ xs 2) ∧
      kuratowskiPair hV S (xs 6) ∈ₛ xs 3) ∨
    (¬ (xs 5 ∈ₛ xs 0) ∧ xs 6 = xs 1)
  have hQ : FODefOn V Q :=
    ((FODefOn.of_mem 5 0).and (FODefOn.ex
      ((FODefOn.all ((FODefOn.of_mem 8 7).iff
        ((FODefOn.of_mem 8 0).and (FODefOn.mem_kuratowskiPair hV 2 5 8)))).and
        (FODefOn.mem_kuratowskiPair hV 3 7 6)))).or
      ((FODefOn.of_mem 5 0).not.and (FODefOn.of_eq 6 1))
  have hF : ∀ n : V, n ∈ₛ omegaSet hV → ∀ y : V,
      ∃! z : V, Q (Fin.snoc (Fin.snoc (Fin.snoc ![A, a₀, R, c] n) y) z) := by
    intro _ _ y
    by_cases hy : y ∈ₛ A
    · let Sy := FODefOn.sepSet hV (FODefOn.mem_kuratowskiPair hV 0 1 2) ![R, y] A
      have hSy_w : ∀ w : V, w ∈ₛ Sy ↔ w ∈ₛ A ∧ kuratowskiPair hV y w ∈ₛ R := fun w ↦ by
        rw [FODefOn.setMem_sepSet_iff]
        exact Iff.rfl
      have hSy_C : Sy ∈ₛ C := (hC_mem Sy).mpr
        ⟨(setMem_powersetSet_iff hV).mpr fun w hw ↦ (hSy_w w).mp hw |>.1, y, hy, hSy_w⟩
      obtain ⟨z, -, p, hpc, hp_pair⟩ := hc2 Sy hSy_C
      have hp_eq : kuratowskiPair hV Sy z ∈ₛ c :=
        ((isKuratowskiPair_iff_eq hV).mp hp_pair) ▸ hpc
      refine ⟨z, Or.inl ⟨hy, Sy, hSy_w, hp_eq⟩, fun z' hz' ↦ ?_⟩
      rcases hz' with ⟨-, S', hS', hp'⟩ | ⟨hny, -⟩
      · have hSeq : S' = Sy := ext_of_model hV fun w ↦ (hS' w).trans (hSy_w w).symm
        exact hc3 Sy z' z (kuratowskiPair hV Sy z') (kuratowskiPair hV Sy z)
          (hSeq ▸ hp') hp_eq
          (isKuratowskiPair_kuratowskiPair hV Sy z')
          (isKuratowskiPair_kuratowskiPair hV Sy z)
      · exact (hny hy).elim
    · refine ⟨a₀, Or.inr ⟨hy, rfl⟩, fun z' hz' ↦ ?_⟩
      change (y ∈ₛ A ∧ _) ∨ (¬ (y ∈ₛ A) ∧ z' = a₀) at hz'
      rcases hz' with ⟨hy', -⟩ | ⟨-, hz'⟩
      · exact (hy hy').elim
      · exact hz'
  obtain ⟨f, ⟨hf_fn, hf_dom, hf_tot, hf_0, hf_step⟩, -⟩ :=
    exists_omegaSeq_of_formula hV hQ ![A, a₀, R, c] a₀ hF
  have hf_inA : ∀ n : V, n ∈ₛ omegaSet hV → fnApp hV f n ∈ₛ A := by
    have hQA : FODefOn V (fun xs : Fin 3 → V ↦
        ∃ y : V, kuratowskiPair hV (xs 2) y ∈ₛ xs 1 ∧ y ∈ₛ xs 0) :=
      (FODefOn.ex ((FODefOn.mem_kuratowskiPair hV 1 2 3).and (FODefOn.of_mem 3 0))).congr
        fun _ ↦ Iff.rfl
    have h0mem : kuratowskiPair hV (emptySet hV) a₀ ∈ₛ f := by
      obtain ⟨y, hy⟩ := hf_tot (emptySet hV) (emptySet_mem_omegaSet hV)
      rwa [← fnApp_eq_of_mem hV hf_fn hy, hf_0] at hy
    have hind := omegaSet_induction₂ hV
      (fun a s k ↦ ∃ y : V, kuratowskiPair hV k y ∈ₛ s ∧ y ∈ₛ a) hQA A f ⟨a₀, h0mem, ha₀⟩
      (fun n hn ih ↦ by
        obtain ⟨y, hy, hyA⟩ := ih
        have hy_eq : fnApp hV f n = y := fnApp_eq_of_mem hV hf_fn hy
        rcases hf_step n hn with ⟨-, S, hS, hSc⟩ | ⟨hnA, -⟩
        · obtain ⟨S', hS'C, z, hzS', hp'⟩ := hc1 _ hSc
          obtain ⟨hSeq, hz_eq⟩ := (kuratowskiPair_inj hV).mp ((isKuratowskiPair_iff_eq hV).mp hp')
          obtain ⟨-, x, -, hS'w⟩ := (hC_mem S').mp hS'C
          change fnApp hV f (succSet hV n) = z at hz_eq
          have hzA : fnApp hV f (succSet hV n) ∈ₛ A :=
            ((hS'w (fnApp hV f (succSet hV n))).mp (hz_eq ▸ hzS')).1
          obtain ⟨z', hz'⟩ := hf_tot (succSet hV n) (succSet_mem_omegaSet hV hn)
          rw [← fnApp_eq_of_mem hV hf_fn hz'] at hz'
          exact ⟨fnApp hV f (succSet hV n), hz', hzA⟩
        · exact (hnA (hy_eq ▸ hyA)).elim)
    intro n hn
    obtain ⟨y, hy, hyA⟩ := hind n hn
    rwa [fnApp_eq_of_mem hV hf_fn hy]
  refine ⟨f, (isMapInto_iff hV).mpr ⟨fun p hp ↦ ?_, fun k hk ↦ ?_⟩, hf_0, fun n hn ↦ ?_⟩
  · obtain ⟨k, y, hkω, rfl⟩ := hf_dom p hp
    exact ⟨k, y, hkω, (fnApp_eq_of_mem hV hf_fn hp) ▸ hf_inA k hkω, rfl⟩
  · obtain ⟨y, hy⟩ := hf_tot k hk
    exact ⟨y, hy, fun y' hy' ↦ hf_fn.2 k y' y hy' hy⟩
  · rcases hf_step n hn with ⟨-, S, hS, hSc⟩ | ⟨hnA, -⟩
    · obtain ⟨S', -, z, hzS', hp'⟩ := hc1 _ hSc
      obtain ⟨hSeq, hz_eq⟩ := (kuratowskiPair_inj hV).mp ((isKuratowskiPair_iff_eq hV).mp hp')
      change ∀ w : V, w ∈ₛ S ↔ w ∈ₛ A ∧ kuratowskiPair hV (fnApp hV f n) w ∈ₛ R at hS
      change fnApp hV f (succSet hV n) = z at hz_eq
      exact ((hS (fnApp hV f (succSet hV n))).mp (hz_eq ▸ hSeq ▸ hzS')).2
    · exact (hnA (hf_inA n hn)).elim

end OmegaRec

end FirstOrder.Language
