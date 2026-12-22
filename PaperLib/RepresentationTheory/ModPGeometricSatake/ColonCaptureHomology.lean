module

public import PaperLib.RingTheory.KrullDimension.SystemOfParameters
public import Mathlib.Algebra.Category.ModuleCat.Ext.Finite
public import TauCeti.RingTheory.RegularLocalRing.ProjectiveDimension

import Mathlib.Algebra.Category.ModuleCat.Projective
import TauCeti.Algebra.Homology.Ext.Presentation
import TauCeti.RingTheory.Depth.Basic
import TauCeti.RingTheory.LocalRing.Module
import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

/-!
# Elementary Chain Complexes, Mapping Cones, and `Ext` Dimension Shifting

This module provides the homological engine used for uniform colon capturing over a regular local
ring `T` of dimension `m`:

1. An `ℕ`-indexed chain-complex structure `ChainCpx T`, its sign-free mapping cone `cone` and
   iterated cone `coneList`, cohomology annihilation `KillsCohomology`, and null-homotopy lifting.
2. Construction of finite free resolutions over `T` (`exists_finiteFreeResolution`) and the
   identification of their dual cohomology with `Ext` (`cohomSuccEquivExt`).
3. Dimension shifting for complexes with finite-length homology (`extMaxEquivCohomSucc`), yielding
   `Extᵐ_T(H₁(D), T) ≃ₗ[T] H^{m+1}(Hom_T(D, T))`.
4. The null-homotopy annihilation lemma (`annihilates_of_annihilates_extMax`): if a finite
   `T`-module `L` has `Extᵖ_T(L, T) = 0` for all `p < m` and `a : T` kills `Extᵐ_T(L, T)`, then
   `a` annihilates `L`.
-/

universe u

@[expose] public section

namespace RingTheory

section ElementaryChainCpx

/-- An `ℕ`-indexed chain complex of `T`-modules `⋯ → X 2 → X 1 → X 0 → 0`. -/
structure ChainCpx (T : Type u) [CommRing T] where
  /-- The underlying `ℕ`-graded family of modules. -/
  X : ℕ → Type u
  /-- The additive group structure on each term `X n`. -/
  addCommGroup : ∀ n, AddCommGroup (X n)
  /-- The `T`-module structure on each term `X n`. -/
  module : ∀ n, Module T (X n)
  /-- The differentials `d n : X (n + 1) →ₗ[T] X n`. -/
  d : ∀ n, X (n + 1) →ₗ[T] X n
  /-- The chain complex condition `d n ∘ d (n + 1) = 0`. -/
  d_comp : ∀ n, (d n).comp (d (n + 1)) = 0

attribute [instance] ChainCpx.addCommGroup ChainCpx.module

namespace ChainCpx

variable {T : Type u} [CommRing T]

lemma d_d (C : ChainCpx T) (n : ℕ) (x : C.X (n + 2)) : C.d n (C.d (n + 1) x) = 0 :=
  LinearMap.congr_fun (C.d_comp n) x

/-- The `n`-th dual differential `Hom_T(X n, T) → Hom_T(X (n + 1), T)`. -/
def dualD (C : ChainCpx T) (n : ℕ) : (C.X n →ₗ[T] T) →ₗ[T] (C.X (n + 1) →ₗ[T] T) where
  toFun f := f.comp (C.d n)
  map_add' _ _ := by ext x; simp
  map_smul' _ _ := by ext x; simp

@[simp]
lemma dualD_apply (C : ChainCpx T) (n : ℕ) (f : C.X n →ₗ[T] T) (x : C.X (n + 1)) :
    C.dualD n f x = f (C.d n x) := rfl

lemma dualD_comp (C : ChainCpx T) (n : ℕ) : (C.dualD (n + 1)).comp (C.dualD n) = 0 := by
  ext f x
  change f (C.d n (C.d (n + 1) x)) = 0
  rw [C.d_d n x, map_zero]

@[simp]
lemma dualD_dualD (C : ChainCpx T) (n : ℕ) (f : C.X n →ₗ[T] T) :
    C.dualD (n + 1) (C.dualD n f) = 0 :=
  LinearMap.congr_fun (C.dualD_comp n) f

/-- The `(n + 1)`-st cohomology module `H^{n+1}(Hom_T(C, T))`. -/
abbrev cohomSucc (C : ChainCpx T) (n : ℕ) : Type u :=
  LinearMap.ker (C.dualD (n + 1)) ⧸
    Submodule.comap (LinearMap.ker (C.dualD (n + 1))).subtype (LinearMap.range (C.dualD n))

/-- The `n`-th cycles submodule `Z_n(C) ≤ C.X n` (`Z_0 = ⊤`, `Z_{n+1} = ker (d n)`). -/
abbrev cyclesSub (C : ChainCpx T) : ∀ n, Submodule T (C.X n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (C.d n)

/-- The `n`-th boundaries submodule `B_n(C) = range (d n) ≤ C.X n`. -/
abbrev boundariesSub (C : ChainCpx T) (n : ℕ) : Submodule T (C.X n) :=
  LinearMap.range (C.d n)

lemma boundariesSub_le_cyclesSub (C : ChainCpx T) :
    ∀ n, C.boundariesSub n ≤ C.cyclesSub n
  | 0 => le_top
  | n + 1 => by
    rintro _ ⟨x, rfl⟩
    exact LinearMap.mem_ker.mpr (C.d_d n x)

/-- The `n`-th homology module `H_n(C)`. -/
def homol (C : ChainCpx T) : ℕ → Type u
  | 0 => C.X 0 ⧸ LinearMap.range (C.d 0)
  | n + 1 =>
    LinearMap.ker (C.d n) ⧸
      Submodule.comap (LinearMap.ker (C.d n)).subtype (LinearMap.range (C.d (n + 1)))

instance homolAddCommGroup (C : ChainCpx T) : ∀ n, AddCommGroup (C.homol n)
  | 0 => inferInstanceAs (AddCommGroup (C.X 0 ⧸ LinearMap.range (C.d 0)))
  | n + 1 =>
    inferInstanceAs (AddCommGroup
      (LinearMap.ker (C.d n) ⧸
        Submodule.comap (LinearMap.ker (C.d n)).subtype (LinearMap.range (C.d (n + 1)))))

instance homolModule (C : ChainCpx T) : ∀ n, Module T (C.homol n)
  | 0 => inferInstanceAs (Module T (C.X 0 ⧸ LinearMap.range (C.d 0)))
  | n + 1 =>
    inferInstanceAs (Module T
      (LinearMap.ker (C.d n) ⧸
        Submodule.comap (LinearMap.ker (C.d n)).subtype (LinearMap.range (C.d (n + 1)))))

/-- `a` annihilates `H^{j+1}(Hom_T(C, T))` for all `j ≥ k`. -/
def KillsCohomology (C : ChainCpx T) (k : ℕ) (a : T) : Prop :=
  ∀ j ≥ k, ∀ f : C.X (j + 1) →ₗ[T] T, f.comp (C.d (j + 1)) = 0 →
    ∃ g : C.X j →ₗ[T] T, a • f = g.comp (C.d j)

lemma killsCohomology_iff (C : ChainCpx T) (k : ℕ) (a : T) :
    C.KillsCohomology k a ↔ ∀ j ≥ k, ∀ x : C.cohomSucc j, a • x = 0 := by
  constructor
  · intro h j hj x
    induction x using Submodule.Quotient.induction_on with | H f =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      obtain ⟨g, hg⟩ := h j hj f.val (LinearMap.mem_ker.mp f.property)
      exact ⟨g, hg.symm⟩
  · intro h j hj f hf
    have h0 := h j hj (Submodule.Quotient.mk ⟨f, LinearMap.mem_ker.mpr hf⟩)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨g, hg⟩ := h0
    exact ⟨g, hg.symm⟩

/-- Sign-free mapping cone of multiplication by `w : T` on `C`. -/
def cone (C : ChainCpx T) (w : T) : ChainCpx T where
  X
    | 0 => C.X 0
    | n + 1 => C.X (n + 1) × C.X n
  addCommGroup
    | 0 => C.addCommGroup 0
    | n + 1 => inferInstanceAs (AddCommGroup (C.X (n + 1) × C.X n))
  module
    | 0 => C.module 0
    | n + 1 => inferInstanceAs (Module T (C.X (n + 1) × C.X n))
  d
    | 0 =>
      { toFun := fun p ↦ C.d 0 p.1 + w • p.2
        map_add' := fun p q ↦ by simp [smul_add]; abel
        map_smul' := fun r p ↦ by simp [smul_add, smul_comm r w] }
    | n + 1 =>
      { toFun := fun p ↦ (C.d (n + 1) p.1 + w • p.2, -C.d n p.2)
        map_add' := fun p q ↦ by
          ext <;> simp [smul_add] <;> abel
        map_smul' := fun r p ↦ by
          ext <;> simp [smul_add, smul_comm r w] }
  d_comp
    | 0 => LinearMap.ext fun ⟨x, y⟩ ↦ by
      change C.d 0 (C.d 1 x + w • y) + w • (-C.d 0 y) = 0
      rw [map_add, map_smul, C.d_d 0 x, zero_add, smul_neg, add_neg_cancel]
    | n + 1 => LinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext
      (by
        change C.d (n + 1) (C.d (n + 2) x + w • y) + w • (-C.d (n + 1) y) = 0
        rw [map_add, map_smul, C.d_d (n + 1) x, zero_add, smul_neg, add_neg_cancel])
      (by
        change -C.d n (-C.d (n + 1) y) = 0
        rw [map_neg, C.d_d n y, neg_zero, neg_zero])

lemma cone_finite (C : ChainCpx T) (w : T) (h : ∀ n, Module.Finite T (C.X n)) :
    ∀ n, Module.Finite T ((C.cone w).X n)
  | 0 => h 0
  | n + 1 =>
    have := h (n + 1)
    have := h n
    inferInstanceAs (Module.Finite T (C.X (n + 1) × C.X n))

lemma cone_free (C : ChainCpx T) (w : T) (h : ∀ n, Module.Free T (C.X n)) :
    ∀ n, Module.Free T ((C.cone w).X n)
  | 0 => h 0
  | n + 1 =>
    have := h (n + 1)
    have := h n
    inferInstanceAs (Module.Free T (C.X (n + 1) × C.X n))

lemma KillsCohomology.cone {C : ChainCpx T} {k : ℕ} {a : T}
    (hC : C.KillsCohomology k a) (w : T) : (C.cone w).KillsCohomology (k + 1) (a * a) := by
  intro j hj F hF
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hnk : k ≤ n := by omega
  let F' : C.X (n + 2) × C.X (n + 1) →ₗ[T] T := F
  let f₁ : C.X (n + 2) →ₗ[T] T := F'.comp (LinearMap.inl T (C.X (n + 2)) (C.X (n + 1)))
  let f₂ : C.X (n + 1) →ₗ[T] T := F'.comp (LinearMap.inr T (C.X (n + 2)) (C.X (n + 1)))
  have hF_split : ∀ p : C.X (n + 2) × C.X (n + 1), F' p = f₁ p.1 + f₂ p.2 := fun ⟨x, y⟩ ↦ by
    change F' (x, y) = F' (x, 0) + F' (0, y)
    rw [← map_add]; simp
  have hf₁ : f₁.comp (C.d (n + 2)) = 0 := by
    ext x
    have h0 := LinearMap.congr_fun hF (x, (0 : C.X (n + 2)))
    change F' (C.d (n + 2) x + w • 0, -C.d (n + 1) 0) = 0 at h0
    simpa [f₁] using h0
  have hf₂ : f₂.comp (C.d (n + 1)) = w • f₁ := by
    ext y
    have h0 := LinearMap.congr_fun hF ((0 : C.X (n + 3)), y)
    change F' (C.d (n + 2) 0 + w • y, -C.d (n + 1) y) = 0 at h0
    rw [map_zero, zero_add, hF_split, map_smul, map_neg] at h0
    exact (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using h0)).symm
  obtain ⟨g₁, hg₁⟩ := hC (n + 1) (by omega) f₁ hf₁
  let h : C.X (n + 1) →ₗ[T] T := a • f₂ - w • g₁
  have hh : h.comp (C.d (n + 1)) = 0 := by
    ext y
    change a • f₂ (C.d (n + 1) y) - w • g₁ (C.d (n + 1) y) = 0
    have h1 : f₂ (C.d (n + 1) y) = w • f₁ y := LinearMap.congr_fun hf₂ y
    have h2 : g₁ (C.d (n + 1) y) = a • f₁ y := (LinearMap.congr_fun hg₁ y).symm
    rw [h1, h2, smul_comm, sub_self]
  obtain ⟨g₂, hg₂⟩ := hC n hnk h hh
  let G : (C.cone w).X (n + 1) →ₗ[T] T :=
    (a • g₁).comp (LinearMap.fst T (C.X (n + 1)) (C.X n)) -
      g₂.comp (LinearMap.snd T (C.X (n + 1)) (C.X n))
  refine ⟨G, LinearMap.ext fun ⟨x, y⟩ ↦ ?_⟩
  change (a * a) • F' (x, y) = G (C.d (n + 1) x + w • y, -C.d n y)
  rw [hF_split]
  have h1 : g₁ (C.d (n + 1) x) = a • f₁ x := (LinearMap.congr_fun hg₁ x).symm
  have h2 : g₂ (C.d n y) = a • (a • f₂ y - w • g₁ y) := (LinearMap.congr_fun hg₂ y).symm
  change (a * a) • (f₁ x + f₂ y) =
    (a • g₁) (C.d (n + 1) x + w • y) - g₂ (-C.d n y)
  simp only [LinearMap.smul_apply, map_add, map_smul, map_neg, h1, h2, sub_neg_eq_add,
    smul_eq_mul]
  ring

/-- Iterated mapping cone over a list `ws`: `coneList C (w :: ws) = (coneList C ws).cone w`. -/
def coneList (C : ChainCpx T) : List T → ChainCpx T
  | [] => C
  | w :: ws => (C.coneList ws).cone w

/-- Canonical identification of degree `0` of `coneList C ws` with `C.X 0`. -/
def coneListX0Equiv (C : ChainCpx T) : ∀ ws : List T, (C.coneList ws).X 0 ≃ₗ[T] C.X 0
  | [] => LinearEquiv.refl T (C.X 0)
  | _ :: ws => C.coneListX0Equiv ws

lemma coneList_finite (C : ChainCpx T) (h : ∀ n, Module.Finite T (C.X n)) :
    ∀ ws : List T, ∀ n, Module.Finite T ((C.coneList ws).X n)
  | [] => h
  | w :: ws => (C.coneList ws).cone_finite w (C.coneList_finite h ws)

lemma coneList_free (C : ChainCpx T) (h : ∀ n, Module.Free T (C.X n)) :
    ∀ ws : List T, ∀ n, Module.Free T ((C.coneList ws).X n)
  | [] => h
  | w :: ws => (C.coneList ws).cone_free w (C.coneList_free h ws)

lemma KillsCohomology.coneList {C : ChainCpx T} {k : ℕ} {a : T}
    (hC : C.KillsCohomology k a) :
    ∀ ws : List T, (C.coneList ws).KillsCohomology (k + ws.length) (a ^ (2 ^ ws.length))
  | [] => by simpa [ChainCpx.coneList] using hC
  | w :: ws => by
    have ih := hC.coneList ws
    have hstep := ih.cone w
    have hpow : a ^ 2 ^ ws.length * a ^ 2 ^ ws.length = a ^ 2 ^ (w :: ws).length := by
      rw [← pow_add, List.length_cons, pow_succ, mul_two]
    simpa [ChainCpx.coneList, List.length_cons, Nat.add_assoc, hpow] using hstep

/-- `r • id` is chain-null-homotopic on `C`. -/
def IsNullHomotopic (C : ChainCpx T) (r : T) : Prop :=
  ∃ h : ∀ n, C.X n →ₗ[T] C.X (n + 1),
    (C.d 0).comp (h 0) = r • LinearMap.id ∧
    ∀ n, (C.d (n + 1)).comp (h (n + 1)) + (h n).comp (C.d n) = r • LinearMap.id

lemma isNullHomotopic_cone_self (C : ChainCpx T) (w : T) :
    (C.cone w).IsNullHomotopic w := by
  refine ⟨fun
    | 0 => LinearMap.inr T (C.X 1) (C.X 0)
    | n + 1 => (LinearMap.inr T (C.X (n + 2)) (C.X (n + 1))).comp
        (LinearMap.fst T (C.X (n + 1)) (C.X n)), ?_, ?_⟩
  · refine LinearMap.ext fun (x : C.X 0) ↦ ?_
    change C.d 0 0 + w • x = w • x
    rw [map_zero, zero_add]
  · intro n
    cases n with
    | zero =>
      refine LinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext ?_ ?_
      · change C.d 1 0 + w • x + 0 = w • x
        rw [map_zero, zero_add, add_zero]
      · change -C.d 0 x + (C.d 0 x + w • y) = w • y
        abel
    | succ n =>
      refine LinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext ?_ ?_
      · change C.d (n + 2) 0 + w • x + 0 = w • x
        rw [map_zero, zero_add, add_zero]
      · change -C.d (n + 1) x + (C.d (n + 1) x + w • y) = w • y
        abel

lemma IsNullHomotopic.cone {C : ChainCpx T} {r : T} (hr : C.IsNullHomotopic r) (w : T) :
    (C.cone w).IsNullHomotopic r := by
  obtain ⟨h, h0, hn⟩ := hr
  refine ⟨fun
    | 0 =>
      { toFun := fun (x : C.X 0) ↦ ((h 0 x, 0) : C.X 1 × C.X 0)
        map_add' := fun x y ↦ Prod.ext (map_add (h 0) x y) (add_zero 0).symm
        map_smul' := fun a x ↦ Prod.ext (map_smul (h 0) a x) (smul_zero a).symm }
    | n + 1 =>
      { toFun := fun (p : C.X (n + 1) × C.X n) ↦ ((h (n + 1) p.1, -h n p.2) :
            C.X (n + 2) × C.X (n + 1))
        map_add' := fun p q ↦ Prod.ext (map_add (h (n + 1)) p.1 q.1) (by
          change -(h n (p.2 + q.2)) = -h n p.2 + -h n q.2
          rw [map_add, neg_add])
        map_smul' := fun a p ↦ Prod.ext (map_smul (h (n + 1)) a p.1) (by
          change -(h n (a • p.2)) = a • -h n p.2
          rw [map_smul, smul_neg]) }, ?_, ?_⟩
  · refine LinearMap.ext fun (x : C.X 0) ↦ ?_
    change C.d 0 (h 0 x) + w • 0 = r • x
    rw [smul_zero, add_zero]
    exact LinearMap.congr_fun h0 x
  · intro n
    cases n with
    | zero =>
      refine LinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext ?_ ?_
      · change C.d 1 (h 1 x) + w • (-h 0 y) + h 0 (C.d 0 x + w • y) = r • x
        rw [map_add, map_smul, smul_neg]
        have h1 : C.d 1 (h 1 x) + h 0 (C.d 0 x) = r • x := LinearMap.congr_fun (hn 0) x
        calc
          C.d 1 (h 1 x) + -(w • h 0 y) + (h 0 (C.d 0 x) + w • h 0 y)
              = C.d 1 (h 1 x) + h 0 (C.d 0 x) := by abel
          _ = r • x := h1
      · change -C.d 0 (-h 0 y) + 0 = r • y
        rw [map_neg, neg_neg, add_zero]
        exact LinearMap.congr_fun h0 y
    | succ n =>
      refine LinearMap.ext fun ⟨x, y⟩ ↦ Prod.ext ?_ ?_
      · change C.d (n + 2) (h (n + 2) x) + w • (-h (n + 1) y) +
            h (n + 1) (C.d (n + 1) x + w • y) = r • x
        rw [map_add, map_smul, smul_neg]
        have h1 : C.d (n + 2) (h (n + 2) x) + h (n + 1) (C.d (n + 1) x) = r • x :=
          LinearMap.congr_fun (hn (n + 1)) x
        calc
          C.d (n + 2) (h (n + 2) x) + -(w • h (n + 1) y) +
              (h (n + 1) (C.d (n + 1) x) + w • h (n + 1) y)
              = C.d (n + 2) (h (n + 2) x) + h (n + 1) (C.d (n + 1) x) := by abel
          _ = r • x := h1
      · change -C.d (n + 1) (-h (n + 1) y) + -h n (-C.d n y) = r • y
        rw [map_neg, neg_neg, map_neg, neg_neg]
        exact LinearMap.congr_fun (hn n) y

lemma IsNullHomotopic.coneList {C : ChainCpx T} {r : T} (hr : C.IsNullHomotopic r) :
    ∀ ws : List T, (C.coneList ws).IsNullHomotopic r
  | [] => hr
  | w :: ws => (hr.coneList ws).cone w

lemma isNullHomotopic_coneList_of_mem (C : ChainCpx T) :
    ∀ {ws : List T} {w : T}, w ∈ ws → (C.coneList ws).IsNullHomotopic w
  | _ :: ws, _, List.Mem.head _ => (C.coneList ws).isNullHomotopic_cone_self _
  | u :: _, _, List.Mem.tail _ hmem => (C.isNullHomotopic_coneList_of_mem hmem).cone u

lemma IsNullHomotopic.mem_annihilator_homol {C : ChainCpx T} {r : T}
    (hr : C.IsNullHomotopic r) (n : ℕ) : r ∈ Module.annihilator T (C.homol n) := by
  obtain ⟨h, h0, hn⟩ := hr
  rw [Module.mem_annihilator]
  cases n with
  | zero =>
    intro x
    induction x using Submodule.Quotient.induction_on with | H x =>
      change (Submodule.Quotient.mk (r • x) : C.X 0 ⧸ LinearMap.range (C.d 0)) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact ⟨h 0 x, LinearMap.congr_fun h0 x⟩
  | succ n =>
    intro x
    induction x using Submodule.Quotient.induction_on with | H x =>
      change (Submodule.Quotient.mk (r • x) : LinearMap.ker (C.d n) ⧸
        Submodule.comap (LinearMap.ker (C.d n)).subtype (LinearMap.range (C.d (n + 1)))) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      refine ⟨h (n + 1) x.val, ?_⟩
      have heq := LinearMap.congr_fun (hn n) x.val
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.id_apply] at heq
      rw [LinearMap.mem_ker.mp x.property, map_zero, add_zero] at heq
      exact heq

lemma isNullHomotopic_of_exact_of_projective {C : ChainCpx T} {M : Type u}
    [AddCommGroup M] [Module T M] (ε : C.X 0 →ₗ[T] M)
    (hker0 : LinearMap.ker ε = LinearMap.range (C.d 0))
    (hexact : ∀ n, LinearMap.range (C.d (n + 1)) = LinearMap.ker (C.d n))
    (hproj : ∀ n, Module.Projective T (C.X n))
    {r : T} (hr : r ∈ Module.annihilator T M) : C.IsNullHomotopic r := by
  have hlift : ∀ {A B P : Type u} [AddCommGroup A] [Module T A] [AddCommGroup B] [Module T B]
      [AddCommGroup P] [Module T P] [Module.Projective T P]
      (f : A →ₗ[T] B) (g : P →ₗ[T] B), LinearMap.range g ≤ LinearMap.range f →
      ∃ s : P →ₗ[T] A, f.comp s = g := by
    intro A B P _ _ _ _ _ _ _ f g hle
    obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict
      (g.codRestrict _ fun x ↦ hle ⟨x, rfl⟩) f.surjective_rangeRestrict
    exact ⟨s, LinearMap.ext fun x ↦ congrArg Subtype.val (LinearMap.congr_fun hs x)⟩
  have h0_ex : ∃ s : C.X 0 →ₗ[T] C.X 1, (C.d 0).comp s = r • LinearMap.id := by
    have := hproj 0
    refine hlift (C.d 0) (r • LinearMap.id) ?_
    rintro _ ⟨x, rfl⟩
    rw [← hker0, LinearMap.mem_ker, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
    exact Module.mem_annihilator.mp hr (ε x)
  choose h0 hh0 using h0_ex
  have hstep : ∀ (n : ℕ) (prev : C.X n →ₗ[T] C.X (n + 1)),
      (C.d n).comp (r • LinearMap.id - prev.comp (C.d n)) = 0 →
      ∃ next : C.X (n + 1) →ₗ[T] C.X (n + 2),
        (C.d (n + 1)).comp next = r • LinearMap.id - prev.comp (C.d n) := by
    intro n prev hzero
    have := hproj (n + 1)
    refine hlift (C.d (n + 1)) (r • LinearMap.id - prev.comp (C.d n)) ?_
    rintro _ ⟨x, rfl⟩
    rw [hexact n, LinearMap.mem_ker]
    exact LinearMap.congr_fun hzero x
  let S (n : ℕ) := { s : C.X n →ₗ[T] C.X (n + 1) //
    (C.d n).comp (r • LinearMap.id - s.comp (C.d n)) = 0 }
  let build0 : S 0 := ⟨h0, by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, LinearMap.zero_apply, map_sub, map_smul]
    have h := LinearMap.congr_fun hh0 (C.d 0 x)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h
    rw [h, sub_self]⟩
  let step : ∀ n, S n → S (n + 1) := fun n prev ↦
    ⟨Classical.choose (hstep n prev.val prev.property), by
      ext x
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, LinearMap.zero_apply, map_sub, map_smul]
      have h := LinearMap.congr_fun (Classical.choose_spec (hstep n prev.val prev.property)) (C.d
          (n + 1) x)
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply, C.d_d n x, map_zero, sub_zero] at h
      rw [h, sub_self]⟩
  let build : ∀ n, S n := Nat.rec build0 step
  refine ⟨fun n ↦ (build n).val, hh0, fun n ↦ ?_⟩
  have hnext : (C.d (n + 1)).comp (build (n + 1)).val =
      r • LinearMap.id - (build n).val.comp (C.d n) :=
    Classical.choose_spec (hstep n (build n).val (build n).property)
  rw [hnext, sub_add_cancel]

/-- If `a` annihilates `H₁(cone C w)`, then `a` annihilates the `w`-torsion of `H₀(C)`. -/
lemma smul_eq_zero_of_smul_homol_cone_one {C : ChainCpx T} {w a : T}
    (ha : ∀ z : (C.cone w).homol 1, a • z = 0) {x : C.X 0}
    (hwx : w • x ∈ LinearMap.range (C.d 0)) : a • x ∈ LinearMap.range (C.d 0) := by
  obtain ⟨u, hu⟩ := hwx
  let cyc : LinearMap.ker ((C.cone w).d 0) :=
    ⟨(-u, x), by
      change C.d 0 (-u) + w • x = 0
      rw [map_neg, hu, neg_add_cancel]⟩
  have h0 : (Submodule.Quotient.mk (a • cyc) : LinearMap.ker ((C.cone w).d 0) ⧸
      Submodule.comap (LinearMap.ker ((C.cone w).d 0)).subtype
        (LinearMap.range ((C.cone w).d 1))) = 0 := ha (Submodule.Quotient.mk cyc)
  rw [Submodule.Quotient.mk_eq_zero] at h0
  obtain ⟨⟨p, q⟩, hpq⟩ := h0
  have h2 := congrArg Prod.snd hpq
  change -C.d 0 q = a • x at h2
  exact ⟨-q, by rw [map_neg, h2]⟩

/-- The image of `d 0` in `coneList C ws` (transported to `C.X 0` via `coneListX0Equiv`) is
`range (C.d 0) ⊔ (Ideal.ofList ws) • ⊤`. -/
lemma range_d_zero_coneList (C : ChainCpx T) :
    ∀ ws : List T,
      (LinearMap.range ((C.coneList ws).d 0)).map (C.coneListX0Equiv ws).toLinearMap =
        LinearMap.range (C.d 0) ⊔ Ideal.ofList ws • (⊤ : Submodule T (C.X 0))
  | [] => by
    simp only [ChainCpx.coneList, ChainCpx.coneListX0Equiv, Ideal.ofList_nil, Submodule.bot_smul,
      sup_bot_eq, LinearEquiv.refl_toLinearMap]
    exact Submodule.map_id (LinearMap.range (C.d 0))
  | w :: ws => by
    have ih := C.range_d_zero_coneList ws
    let D := C.coneList ws
    have hcone : (LinearMap.range ((D.cone w).d 0) : Submodule T (D.X 0)) =
        LinearMap.range (D.d 0) ⊔ Ideal.span {w} • (⊤ : Submodule T (D.X 0)) := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨⟨x₁, x₀⟩, rfl⟩
        exact Submodule.add_mem_sup ⟨x₁, rfl⟩
          (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self w) Submodule.mem_top)
      · refine sup_le ?_ ?_
        · rintro _ ⟨x₁, rfl⟩
          exact ⟨(x₁, 0), by change D.d 0 x₁ + w • 0 = _; simp⟩
        · rw [Submodule.smul_le]
          intro r hr x _
          obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp hr
          refine ⟨(0, t • x), ?_⟩
          change D.d 0 0 + w • (t • x) = (w * t) • x
          rw [map_zero, zero_add, mul_smul]
    have hmap_smul :
        (Ideal.span {w} • (⊤ : Submodule T (D.X 0))).map (C.coneListX0Equiv ws).toLinearMap =
          Ideal.span {w} • (⊤ : Submodule T (C.X 0)) := by
      rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
    have htop : (Ideal.ofList (w :: ws) : Ideal T) • (⊤ : Submodule T (C.X 0)) =
        Ideal.ofList ws • (⊤ : Submodule T (C.X 0)) ⊔
          Ideal.span {w} • (⊤ : Submodule T (C.X 0)) := by
      rw [Ideal.ofList_cons, sup_comm, Submodule.sup_smul]
    change (LinearMap.range ((D.cone w).d 0) : Submodule T (D.X 0)).map
        (C.coneListX0Equiv ws).toLinearMap = _
    rw [hcone, Submodule.map_sup, ih, hmap_smul, htop, sup_assoc]

end ChainCpx

end ElementaryChainCpx

end RingTheory

end

public section

namespace RingTheory

section ExtBridgeAndDualization

open CategoryTheory Abelian IsLocalRing

variable {T : Type u} [CommRing T]

private def quotEquivOfLinearEquiv {M N : Type u} [AddCommGroup M] [Module T M]
    [AddCommGroup N] [Module T N] (e : M ≃ₗ[T] N) (p : Submodule T M) (q : Submodule T N)
    (h : p.map e.toLinearMap = q) : (M ⧸ p) ≃ₗ[T] (N ⧸ q) :=
  LinearEquiv.ofLinearMap
    (Submodule.mapQ p q e.toLinearMap (by rw [← h]; exact Submodule.le_comap_map _ _))
    (Submodule.mapQ q p e.symm.toLinearMap (by
      intro y hy
      rw [← h] at hy
      rcases hy with ⟨x, hx, rfl⟩
      simpa using hx))
    (by
      ext x
      simp)
    (by
      ext x
      simp)

private noncomputable def extLinearEquivOfEq {M Y : ModuleCat.{u} T} {a b : ℕ} (h : a = b) :
    Ext M Y a ≃ₗ[T] Ext M Y b :=
  h ▸ LinearEquiv.refl T (Ext M Y a)

private noncomputable def extLinearEquivOfExactMiddleZero {S : ShortComplex (ModuleCat.{u} T)}
    (hS : S.ShortExact) (Y : ModuleCat.{u} T) (p : ℕ)
    (hp0 : Subsingleton (Ext S.X₂ Y p)) (hp1 : Subsingleton (Ext S.X₂ Y (p + 1))) :
    Ext S.X₁ Y p ≃ₗ[T] Ext S.X₃ Y (p + 1) :=
  LinearEquiv.ofBijective (Ext.precompOfLinear hS.extClass T Y (add_comm 1 p))
    ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ by
      obtain ⟨y, rfl⟩ := (TauCeti.exact_precompOfLinear₁ T hS Y p (p + 1) (add_comm 1 p) x).1 hx
      rw [Subsingleton.elim y 0, map_zero],
    fun e ↦ by
      have h0 : Ext.precompOfLinear (Ext.mk₀ S.g) T Y (zero_add (p + 1)) e = 0 :=
        Subsingleton.elim _ _
      exact (TauCeti.exact_precompOfLinear₃ T hS Y p (p + 1) (add_comm 1 p) e).1 h0⟩

private noncomputable def extLinearEquivOfExactRightZero {S : ShortComplex (ModuleCat.{u} T)}
    (hS : S.ShortExact) (Y : ModuleCat.{u} T) (p : ℕ)
    (hp0 : Subsingleton (Ext S.X₃ Y p)) (hp1 : Subsingleton (Ext S.X₃ Y (p + 1))) :
    Ext S.X₂ Y p ≃ₗ[T] Ext S.X₁ Y p :=
  LinearEquiv.ofBijective (Ext.precompOfLinear (Ext.mk₀ S.f) T Y (zero_add p))
    ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ by
      obtain ⟨y, rfl⟩ := (TauCeti.exact_precompOfLinear T hS Y p x).1 hx
      rw [Subsingleton.elim y 0, map_zero],
    fun e ↦ by
      have h0 : Ext.precompOfLinear hS.extClass T Y (add_comm 1 p) e = 0 :=
        Subsingleton.elim _ _
      exact (TauCeti.exact_precompOfLinear₁ T hS Y p (p + 1) (add_comm 1 p) e).1 h0⟩

/-- `HomCokernel` of an inclusion `K ↪ P` with `0 → K → P → M → 0` short exact and `P` projective
is `T`-linearly isomorphic to `Ext¹(M, T)`. -/
private noncomputable def homCokernelSubtypeEquivExt {P : Type u} [AddCommGroup P] [Module T P]
    [Module.Projective T P] (K : Submodule T P) :
    ((K →ₗ[T] T) ⧸ LinearMap.range
      (LinearMap.lcomp T T K.subtype : (P →ₗ[T] T) →ₗ[T] (K →ₗ[T] T))) ≃ₗ[T]
      Ext (ModuleCat.of T (P ⧸ K)) (ModuleCat.of T T) 1 := by
  let S := K.mkQ.shortComplexKer
  have hS : S.ShortExact := K.mkQ.shortExact_shortComplexKer K.mkQ_surjective
  have : Projective S.X₂ :=
    ModuleCat.projective_of_categoryTheory_projective (P := ModuleCat.of T P)
  have hker : LinearMap.ker K.mkQ = K := Submodule.ker_mkQ K
  let eK : LinearMap.ker K.mkQ ≃ₗ[T] K := LinearEquiv.ofEq _ _ hker
  let eHom : (S.X₁ ⟶ ModuleCat.of T T) ≃ₗ[T] (K →ₗ[T] T) :=
    (ModuleCat.homLinearEquiv (S := T)).trans (LinearEquiv.arrowCongr eK (LinearEquiv.refl T T))
  have hrange : (Linear.leftComp T (ModuleCat.of T T) S.f).range.map eHom.toLinearMap =
      LinearMap.range (LinearMap.lcomp T T K.subtype : (P →ₗ[T] T) →ₗ[T] (K →ₗ[T] T)) := by
    ext φ
    simp only [Submodule.mem_map, LinearMap.mem_range, LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      refine ⟨(ModuleCat.homLinearEquiv (S := T)) g, ?_⟩
      ext ⟨x, hx⟩
      rfl
    · rintro ⟨g, rfl⟩
      refine ⟨Linear.leftComp T (ModuleCat.of T T) S.f (ModuleCat.ofHom g),
        ⟨ModuleCat.ofHom g, rfl⟩, ?_⟩
      ext ⟨x, hx⟩
      rfl
  exact (quotEquivOfLinearEquiv eHom _ _ hrange).symm.trans
    (TauCeti.homCokernelEquivExt T hS (ModuleCat.of T T))

/-- Every finite module over a regular local ring `T` of dimension `m` admits a finite free
resolution of length at most `m`. -/
lemma exists_finiteFreeResolution [IsRegularLocalRing T] {m : ℕ}
    (hm : ringKrullDim T = m) (M : Type u) [AddCommGroup M] [Module T M] [Module.Finite T M] :
    ∃ (F : ChainCpx T) (ε : F.X 0 →ₗ[T] M),
      (∀ n, Module.Finite T (F.X n)) ∧
      (∀ n, Module.Free T (F.X n)) ∧
      (∀ n > m, Subsingleton (F.X n)) ∧
      Function.Surjective ε ∧
      LinearMap.ker ε = LinearMap.range (F.d 0) ∧
      ∀ n, LinearMap.range (F.d (n + 1)) = LinearMap.ker (F.d n) := by
  have haux : ∀ (k : ℕ) (N : Type u) [AddCommGroup N] [Module T N] [Module.Finite T N],
      HasProjectiveDimensionLE (ModuleCat.of T N) k →
      ∃ (F : ChainCpx T) (ε : F.X 0 →ₗ[T] N),
        (∀ n, Module.Finite T (F.X n)) ∧
        (∀ n, Module.Free T (F.X n)) ∧
        (∀ n > k, Subsingleton (F.X n)) ∧
        Function.Surjective ε ∧
        LinearMap.ker ε = LinearMap.range (F.d 0) ∧
        ∀ n, LinearMap.range (F.d (n + 1)) = LinearMap.ker (F.d n) := by
    intro k
    induction k with
    | zero =>
      intro N _ _ _ hpd
      have : Projective (ModuleCat.of T N) :=
        (projective_iff_hasProjectiveDimensionLE_zero _).mpr hpd
      have : Module.Projective T N :=
        ModuleCat.projective_of_module_projective (P := ModuleCat.of T N)
      have : Module.Free T N := Module.free_of_projective_of_isLocalRing
      let F : ChainCpx T :=
        { X := fun | 0 => N | _ + 1 => PUnit
          addCommGroup := fun | 0 => inferInstance | _ + 1 => inferInstance
          module := fun | 0 => inferInstance | _ + 1 => inferInstance
          d := fun _ ↦ 0
          d_comp := fun n ↦ by cases n <;> exact LinearMap.comp_zero 0 }
      refine ⟨F, LinearMap.id, ?_, ?_, ?_, Function.surjective_id, by simp [F], fun n ↦ ?_⟩
      · rintro (_ | n)
        · exact inferInstanceAs (Module.Finite T N)
        · exact inferInstanceAs (Module.Finite T PUnit)
      · rintro (_ | n)
        · exact inferInstanceAs (Module.Free T N)
        · exact Module.Free.of_equiv (LinearEquiv.ofSubsingleton (Fin 0 → T) PUnit)
      · intro n hn
        cases n with
        | zero => omega
        | succ _ => exact inferInstanceAs (Subsingleton PUnit)
      · ext x; simp [F]
    | succ k ih =>
      intro N _ _ _ hpd
      obtain ⟨r, ε, hε⟩ := Module.Finite.exists_fin' T N
      let K := LinearMap.ker ε
      have : Module.Finite T K := inferInstanceAs (Module.Finite T (LinearMap.ker ε))
      have hS : ε.shortComplexKer.ShortExact := ε.shortExact_shortComplexKer hε
      have : Projective ε.shortComplexKer.X₂ :=
        ModuleCat.projective_of_categoryTheory_projective (P := ModuleCat.of T (Fin r → T))
      have hpdK : HasProjectiveDimensionLE (ModuleCat.of T K) k := by
        rw [HasProjectiveDimensionLE, hasProjectiveDimensionLT_iff]
        intro j hj Y e
        obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        have hvan : Subsingleton (Ext (ModuleCat.of T N) Y (q + 2)) :=
          HasProjectiveDimensionLT.subsingleton (ModuleCat.of T N) (k + 2) (q + 2) (by omega) Y
        have hsub : Subsingleton (Ext (ModuleCat.of T K) Y (q + 1)) :=
          (Equiv.ofBijective _ (TauCeti.precomp_extClass_bijective hS Y q)).subsingleton_congr.mpr
            hvan
        exact Subsingleton.elim e 0
      obtain ⟨G, η, hGfin, hGfree, hGsub, hηsurj, hηker, hGex⟩ := ih K hpdK
      let F : ChainCpx T :=
        { X := fun | 0 => Fin r → T | n + 1 => G.X n
          addCommGroup := fun | 0 => inferInstance | n + 1 => G.addCommGroup n
          module := fun | 0 => inferInstance | n + 1 => G.module n
          d := fun | 0 => K.subtype.comp η | n + 1 => G.d n
          d_comp := fun
            | 0 => LinearMap.ext fun x ↦ by
              change (η (G.d 0 x) : Fin r → T) = 0
              have : G.d 0 x ∈ LinearMap.ker η := hηker ▸ ⟨x, rfl⟩
              rw [LinearMap.mem_ker.mp this, Submodule.coe_zero]
            | n + 1 => G.d_comp n }
      refine ⟨F, ε, ?_, ?_, ?_, hε, ?_, ?_⟩
      · rintro (_ | n)
        · exact inferInstanceAs (Module.Finite T (Fin r → T))
        · exact hGfin n
      · rintro (_ | n)
        · exact inferInstanceAs (Module.Free T (Fin r → T))
        · exact hGfree n
      · intro n hn
        cases n with
        | zero => omega
        | succ n => exact hGsub n (by omega)
      · ext x
        simp only [LinearMap.mem_range, F]
        constructor
        · intro hx
          obtain ⟨y, hy⟩ := hηsurj ⟨x, hx⟩
          exact ⟨y, congrArg Subtype.val hy⟩
        · rintro ⟨y, rfl⟩
          exact (η y).property
      · intro n
        cases n with
        | zero =>
          ext y
          simp only [LinearMap.mem_ker, LinearMap.comp_apply, F, ← hηker]
          exact Submodule.coe_eq_zero.symm
        | succ n => exact hGex n
  exact haux m M (TauCeti.IsRegularLocalRing.hasProjectiveDimensionLE hm.le (ModuleCat.of T M))

/-- Cohomology of a projective resolution computes `Ext` as a `T`-module. -/
noncomputable def cohomSuccEquivExt {F : ChainCpx T} {M : Type u}
    [AddCommGroup M] [Module T M] (ε : F.X 0 →ₗ[T] M)
    (hproj : ∀ n, Module.Projective T (F.X n))
    (hsurj : Function.Surjective ε)
    (hker0 : LinearMap.ker ε = LinearMap.range (F.d 0))
    (hexact : ∀ n, LinearMap.range (F.d (n + 1)) = LinearMap.ker (F.d n)) :
    ∀ n : ℕ, F.cohomSucc n ≃ₗ[T] Ext (ModuleCat.of T M) (ModuleCat.of T T) (n + 1) := by
  intro n
  let kerSub : ∀ k : ℕ, Submodule T (F.X k)
    | 0 => LinearMap.ker ε
    | k + 1 => LinearMap.ker (F.d k)
  have hshift : ∀ k : ℕ, ∀ j : ℕ,
      Ext (ModuleCat.of T (kerSub k)) (ModuleCat.of T T) (j + 1) ≃ₗ[T]
        Ext (ModuleCat.of T M) (ModuleCat.of T T) (j + k + 2) := by
    intro k
    induction k with
    | zero =>
      intro j
      let S := ε.shortComplexKer
      have hS : S.ShortExact := ε.shortExact_shortComplexKer hsurj
      have := hproj 0
      have : Projective S.X₂ :=
        ModuleCat.projective_of_categoryTheory_projective (P := ModuleCat.of T (F.X 0))
      exact extLinearEquivOfExactMiddleZero hS (ModuleCat.of T T) (j + 1)
        ⟨fun x y ↦ by rw [Ext.eq_zero_of_projective x, Ext.eq_zero_of_projective y]⟩
        ⟨fun x y ↦ by rw [Ext.eq_zero_of_projective x, Ext.eq_zero_of_projective y]⟩
    | succ k ih =>
      intro j
      have hrange : LinearMap.range (F.d k) = kerSub k := by
        cases k with
        | zero => exact hker0.symm
        | succ k => exact hexact k
      let g : F.X (k + 1) →ₗ[T] kerSub k :=
        (F.d k).codRestrict (kerSub k) fun x ↦ hrange ▸ ⟨x, rfl⟩
      have hg_surj : Function.Surjective g := fun ⟨y, hy⟩ ↦ by
        obtain ⟨x, hx⟩ := hrange.symm ▸ hy
        exact ⟨x, Subtype.ext hx⟩
      have hker_g : LinearMap.ker g = kerSub (k + 1) := by
        ext x; simp [g, kerSub]
      let S := g.shortComplexKer
      have hS : S.ShortExact := g.shortExact_shortComplexKer hg_surj
      have := hproj (k + 1)
      have : Projective S.X₂ :=
        ModuleCat.projective_of_categoryTheory_projective (P := ModuleCat.of T (F.X (k + 1)))
      let eKer : ModuleCat.of T (kerSub (k + 1)) ≅ S.X₁ :=
        (LinearEquiv.ofEq _ _ hker_g.symm).toModuleIso
      let e1 : Ext (ModuleCat.of T (kerSub (k + 1))) (ModuleCat.of T T) (j + 1) ≃ₗ[T]
          Ext S.X₁ (ModuleCat.of T T) (j + 1) :=
        TauCeti.extLinearEquivOfIso T eKer (Iso.refl _) (j + 1)
      let e2 : Ext S.X₁ (ModuleCat.of T T) (j + 1) ≃ₗ[T]
          Ext (ModuleCat.of T (kerSub k)) (ModuleCat.of T T) (j + 2) :=
        extLinearEquivOfExactMiddleZero hS (ModuleCat.of T T) (j + 1)
          ⟨fun x y ↦ by rw [Ext.eq_zero_of_projective x, Ext.eq_zero_of_projective y]⟩
          ⟨fun x y ↦ by rw [Ext.eq_zero_of_projective x, Ext.eq_zero_of_projective y]⟩
      exact (e1.trans e2).trans ((ih (j + 1)).trans (extLinearEquivOfEq (by omega)))
  have hrange_n : LinearMap.range (F.d n) = kerSub n := by
    cases n with
    | zero => exact hker0.symm
    | succ n => exact hexact n
  let g_n : F.X (n + 1) →ₗ[T] kerSub n :=
    (F.d n).codRestrict (kerSub n) fun x ↦ hrange_n ▸ ⟨x, rfl⟩
  have hg_n_surj : Function.Surjective g_n := fun ⟨y, hy⟩ ↦ by
    obtain ⟨x, hx⟩ := hrange_n.symm ▸ hy
    exact ⟨x, Subtype.ext hx⟩
  have hker_gn : LinearMap.ker g_n = LinearMap.range (F.d (n + 1)) := by
    rw [hexact n]; ext x; simp [g_n]
  let eDesc : (kerSub n →ₗ[T] T) ≃ₗ[T] LinearMap.ker (F.dualD (n + 1)) :=
    { toFun := fun φ ↦ ⟨φ.comp g_n, by
        ext x
        change φ (g_n (F.d (n + 1) x)) = 0
        have : F.d (n + 1) x ∈ LinearMap.ker g_n := hker_gn ▸ ⟨x, rfl⟩
        rw [LinearMap.mem_ker.mp this, map_zero]⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp
      invFun := fun f ↦
        (Submodule.liftQ (LinearMap.ker g_n) f.val (by
          rw [hker_gn]
          rintro _ ⟨x, rfl⟩
          exact LinearMap.congr_fun (LinearMap.mem_ker.mp f.property) x)).comp
          (LinearMap.quotKerEquivOfSurjective g_n hg_n_surj).symm.toLinearMap
      left_inv := fun φ ↦ by
        ext y
        obtain ⟨x, rfl⟩ := hg_n_surj y
        simp
      right_inv := fun f ↦ by
        ext x
        simp }
  have hsub :
      (LinearMap.range (LinearMap.lcomp T T (kerSub n).subtype :
        (F.X n →ₗ[T] T) →ₗ[T] (kerSub n →ₗ[T] T))).map eDesc.toLinearMap =
      Submodule.comap (LinearMap.ker (F.dualD (n + 1))).subtype (LinearMap.range (F.dualD n)) := by
    ext f
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap,
      LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
      exact ⟨h, rfl⟩
    · rintro ⟨h, hh⟩
      refine ⟨(LinearMap.lcomp T T (kerSub n).subtype) h, ⟨h, rfl⟩, ?_⟩
      ext x
      exact LinearMap.congr_fun hh x
  have := hproj n
  let eCohom : F.cohomSucc n ≃ₗ[T]
      Ext (ModuleCat.of T (F.X n ⧸ kerSub n)) (ModuleCat.of T T) 1 :=
    (quotEquivOfLinearEquiv eDesc _ _ hsub).symm.trans (homCokernelSubtypeEquivExt (kerSub n))
  cases n with
  | zero =>
    let eQuot : ModuleCat.of T (F.X 0 ⧸ kerSub 0) ≅ ModuleCat.of T M :=
      (LinearMap.quotKerEquivOfSurjective ε hsurj).toModuleIso
    exact eCohom.trans (TauCeti.extLinearEquivOfIso T eQuot (Iso.refl _) 1)
  | succ k =>
    have hrange_k : LinearMap.range (F.d k) = kerSub k := by
      cases k with
      | zero => exact hker0.symm
      | succ k => exact hexact k
    let g_k : F.X (k + 1) →ₗ[T] kerSub k :=
      (F.d k).codRestrict (kerSub k) fun x ↦ hrange_k ▸ ⟨x, rfl⟩
    have hg_k_surj : Function.Surjective g_k := fun ⟨y, hy⟩ ↦ by
      obtain ⟨x, hx⟩ := hrange_k.symm ▸ hy
      exact ⟨x, Subtype.ext hx⟩
    have hker_gk : LinearMap.ker g_k = kerSub (k + 1) := by
      ext x; simp [g_k, kerSub]
    let eQuot : ModuleCat.of T (F.X (k + 1) ⧸ kerSub (k + 1)) ≅ ModuleCat.of T (kerSub k) :=
      ((Submodule.quotEquivOfEq _ _ hker_gk.symm).trans
        (LinearMap.quotKerEquivOfSurjective g_k hg_k_surj)).toModuleIso
    exact (eCohom.trans (TauCeti.extLinearEquivOfIso T eQuot (Iso.refl _) 1)).trans
      ((hshift k 0).trans (extLinearEquivOfEq (by omega)))

/-- Over a regular local ring `T` of dimension `m`, any finite module `L` supported at
`maximalIdeal T` has `Ext^p_T(L, T) = 0` for all `p ≠ m`. -/
lemma subsingleton_ext_of_maximalIdeal_le_radical_annihilator
    [IsRegularLocalRing T] {m : ℕ} (hm : ringKrullDim T = m)
    {L : Type u} [AddCommGroup L] [Module T L] [Module.Finite T L]
    (hL : maximalIdeal T ≤ (Module.annihilator T L).radical) {p : ℕ} (hp : p ≠ m) :
    Subsingleton (Ext (ModuleCat.of T L) (ModuleCat.of T T) p) := by
  rcases lt_or_gt_of_ne hp with hlt | hgt
  · have hsupp : Module.support T (ModuleCat.of T L) ⊆
        PrimeSpectrum.zeroLocus (maximalIdeal T) := by
      rw [Module.support_eq_zeroLocus, PrimeSpectrum.zeroLocus_subset_zeroLocus_iff]
      exact hL
    have hcm : Module.IsCohenMacaulay T T := TauCeti.IsRegularLocalRing.isCohenMacaulay
    have hdepthT : (maximalIdeal T).depth (ModuleCat.of T T) = m := by
      have hd := hcm.depth_eq
      rw [Module.supportDim_self_eq_ringKrullDim, hm] at hd
      exact_mod_cast hd
    have hle := ModuleCat.depth_le_depth_of_support_subset (maximalIdeal T)
      (ModuleCat.of T L) (ModuleCat.of T T) hsupp
    exact ModuleCat.subsingleton_ext_of_lt_depth ((by exact_mod_cast hlt : (p : ℕ∞) < m).trans_le
      (hdepthT ▸ hle))
  · have : HasProjectiveDimensionLE (ModuleCat.of T L) m :=
      TauCeti.IsRegularLocalRing.hasProjectiveDimensionLE hm.le (ModuleCat.of T L)
    exact HasProjectiveDimensionLT.subsingleton (ModuleCat.of T L) (m + 1) p (by omega) _

/-- **Dimension shifting for finite-length homology**: if `D : ChainCpx T` is a complex of finite
free modules over a regular local ring `T` of dimension `m ≥ 2` such that every homology `D.homol n`
is supported at `maximalIdeal T`, then `Extᵐ_T(H₁(D), T) ≃ₗ[T] H^{m+1}(Hom_T(D, T))`. -/
private noncomputable def extMaxEquivCohomSuccAux [IsRegularLocalRing T]
    {m' : ℕ} (hm : ringKrullDim T = (m' + 1 : ℕ)) (hm2 : 2 ≤ m' + 1)
    (D : ChainCpx T) (hfin : ∀ n, Module.Finite T (D.X n))
    (hfree : ∀ n, Module.Free T (D.X n))
    (hsupp : ∀ n, maximalIdeal T ≤ (Module.annihilator T (D.homol n)).radical) :
    Ext (ModuleCat.of T (D.homol 1)) (ModuleCat.of T T) (m' + 1) ≃ₗ[T] D.cohomSucc (m' + 1) := by
  have hm'1 : 1 ≤ m' := by omega
  have hHfin : ∀ n, Module.Finite T (D.homol n) := fun n ↦ by
    cases n with
    | zero =>
      have := hfin 0
      exact inferInstanceAs (Module.Finite T (D.X 0 ⧸ LinearMap.range (D.d 0)))
    | succ n =>
      have := hfin (n + 1)
      exact inferInstanceAs (Module.Finite T
        (LinearMap.ker (D.d n) ⧸
          Submodule.comap (LinearMap.ker (D.d n)).subtype (LinearMap.range (D.d (n + 1)))))
  have hHvan : ∀ n p, p ≠ m' + 1 →
      Subsingleton (Ext (ModuleCat.of T (D.homol n)) (ModuleCat.of T T) p) := fun n p hp ↦ by
    have := hHfin n
    exact subsingleton_ext_of_maximalIdeal_le_radical_annihilator hm (hsupp n) hp
  have hDproj : ∀ n, Projective (ModuleCat.of T (D.X n)) := fun n ↦ by
    have := hfree n
    exact ModuleCat.projective_of_categoryTheory_projective (P := ModuleCat.of T (D.X n))
  have hZ0proj : Projective (ModuleCat.of T (D.cyclesSub 0)) := by
    have := hfree 0
    have : Module.Projective T (D.cyclesSub 0) :=
      Module.Projective.of_equiv (Submodule.topEquiv (R := T) (M := D.X 0)).symm
    exact ModuleCat.projective_of_categoryTheory_projective (P := ModuleCat.of T (D.cyclesSub 0))
  -- Short exact sequence `(A_n) : 0 → Z_{n+1} → D_{n+1} → B_n → 0`.
  have hA : ∀ n : ℕ, (D.d n).rangeRestrict.shortComplexKer.ShortExact := fun n ↦
    (D.d n).rangeRestrict.shortExact_shortComplexKer (D.d n).surjective_rangeRestrict
  have hA_X1 : ∀ n : ℕ,
      ModuleCat.of T (D.cyclesSub (n + 1)) ≅ (D.d n).rangeRestrict.shortComplexKer.X₁ :=
    fun n ↦ (LinearEquiv.ofEq _ _ (by ext x; simp [ChainCpx.cyclesSub])).toModuleIso
  -- Short exact sequence `(B_n) : 0 → B_n → Z_n → H_n → 0`.
  let inclB (n : ℕ) : D.boundariesSub n →ₗ[T] D.cyclesSub n :=
    Submodule.inclusion (D.boundariesSub_le_cyclesSub n)
  let projH : ∀ n : ℕ, D.cyclesSub n →ₗ[T] D.homol n
    | 0 => (LinearMap.range (D.d 0)).mkQ.comp (Submodule.topEquiv (R := T) (M := D.X 0)).toLinearMap
    | n + 1 =>
      (Submodule.comap (LinearMap.ker (D.d n)).subtype (LinearMap.range (D.d (n + 1)))).mkQ
  have hprojH_surj : ∀ n, Function.Surjective (projH n) := fun n ↦ by
    cases n with
    | zero => exact (Submodule.mkQ_surjective _).comp Submodule.topEquiv.surjective
    | succ n => exact Submodule.mkQ_surjective _
  have hB_ker : ∀ n, LinearMap.ker (projH n) = LinearMap.range (inclB n) := fun n ↦ by
    cases n with
    | zero =>
      ext ⟨x, hx⟩
      constructor
      · intro h
        have h' : x ∈ LinearMap.range (D.d 0) :=
          (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp h)
        exact ⟨⟨x, h'⟩, rfl⟩
      · rintro ⟨⟨y, hy⟩, heq⟩
        have hxy : y = x := congrArg Subtype.val heq
        exact LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero _).mpr (hxy ▸ hy))
    | succ n =>
      ext ⟨x, hx⟩
      constructor
      · intro h
        have h' : x ∈ LinearMap.range (D.d (n + 1)) :=
          Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp h))
        exact ⟨⟨x, h'⟩, rfl⟩
      · rintro ⟨⟨y, hy⟩, heq⟩
        have hxy : y = x := congrArg Subtype.val heq
        exact LinearMap.mem_ker.mpr
          ((Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_comap.mpr (hxy ▸ hy)))
  let hB_X1 : ∀ n, ModuleCat.of T (D.boundariesSub n) ≅ (projH n).shortComplexKer.X₁ := fun n ↦
    ((LinearEquiv.ofInjective (inclB n) (Submodule.inclusion_injective _)).trans
      (LinearEquiv.ofEq _ _ (hB_ker n).symm)).toModuleIso
  have hB_ex : ∀ n, (projH n).shortComplexKer.ShortExact := fun n ↦
    (projH n).shortExact_shortComplexKer (hprojH_surj n)
  -- Step 1: `Ext^p(B_0, T) = 0` for all `p ≥ m' + 1`.
  have hB0_van : ∀ p ≥ m' + 1,
      Subsingleton (Ext (ModuleCat.of T (D.boundariesSub 0)) (ModuleCat.of T T) p) := by
    intro p hp
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    have eB0 : Ext (ModuleCat.of T (D.boundariesSub 0)) (ModuleCat.of T T) (q + 1) ≃ₗ[T]
        Ext (ModuleCat.of T (D.homol 0)) (ModuleCat.of T T) (q + 2) :=
      (TauCeti.extLinearEquivOfIso T (hB_X1 0) (Iso.refl _) (q + 1)).trans <|
        extLinearEquivOfExactMiddleZero (hB_ex 0) (ModuleCat.of T T) (q + 1)
          ⟨fun x y ↦ by rw [Ext.eq_zero_of_projective x, Ext.eq_zero_of_projective y]⟩
          ⟨fun x y ↦ by rw [Ext.eq_zero_of_projective x, Ext.eq_zero_of_projective y]⟩
    exact eB0.toEquiv.subsingleton_congr.mpr (hHvan 0 (q + 2) (by omega))
  -- Step 2: `Ext^p(Z_1, T) = 0` for `p ≥ m'` (note `m' ≥ 1` so `p ≥ 1`).
  have hZ1_van : ∀ p ≥ m',
      Subsingleton (Ext (ModuleCat.of T (D.cyclesSub 1)) (ModuleCat.of T T) p) := by
    intro p hp
    have := hDproj 1
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
    have eZ1 : Ext (ModuleCat.of T (D.cyclesSub 1)) (ModuleCat.of T T) (q + 1) ≃ₗ[T]
        Ext (ModuleCat.of T (D.boundariesSub 0)) (ModuleCat.of T T) (q + 2) :=
      (TauCeti.extLinearEquivOfIso T (hA_X1 0) (Iso.refl _) (q + 1)).trans <|
        extLinearEquivOfExactMiddleZero (hA 0) (ModuleCat.of T T) (q + 1)
          ⟨fun x y ↦ by rw [Ext.eq_zero_of_projective x, Ext.eq_zero_of_projective y]⟩
          ⟨fun x y ↦ by rw [Ext.eq_zero_of_projective x, Ext.eq_zero_of_projective y]⟩
    exact eZ1.toEquiv.subsingleton_congr.mpr (hB0_van (q + 2) (by omega))
  -- Step 3: `Ext^{m'+1}(H_1, T) ≃ₗ[T] Ext^{m'}(B_1, T)`.
  let eH1 : Ext (ModuleCat.of T (D.homol 1)) (ModuleCat.of T T) (m' + 1) ≃ₗ[T]
      Ext (ModuleCat.of T (D.boundariesSub 1)) (ModuleCat.of T T) m' :=
    ((TauCeti.extLinearEquivOfIso T (hB_X1 1) (Iso.refl _) m').trans <|
      extLinearEquivOfExactMiddleZero (hB_ex 1) (ModuleCat.of T T) m'
        (hZ1_van m' le_rfl) (hZ1_van (m' + 1) (by omega))).symm
  -- Step 4: Downward shift `Ext^{k+1}(B_r, T) ≃ₗ[T] Ext^1(B_{m'}, T)` (`1 ≤ r`, `r + k = m'`).
  have hdiag : ∀ (k r : ℕ), 1 ≤ r → r + k = m' →
      Ext (ModuleCat.of T (D.boundariesSub r)) (ModuleCat.of T T) (k + 1) ≃ₗ[T]
        Ext (ModuleCat.of T (D.boundariesSub m')) (ModuleCat.of T T) 1 := by
    intro k
    induction k with
    | zero =>
      intro r _ hr
      have hr' : r = m' := by omega
      subst hr'
      exact LinearEquiv.refl T _
    | succ k ih =>
      intro r hr1 hr
      have := hDproj (r + 1)
      let eA : Ext (ModuleCat.of T (D.cyclesSub (r + 1))) (ModuleCat.of T T) (k + 1) ≃ₗ[T]
          Ext (ModuleCat.of T (D.boundariesSub r)) (ModuleCat.of T T) (k + 2) :=
        (TauCeti.extLinearEquivOfIso T (hA_X1 r) (Iso.refl _) (k + 1)).trans <|
          extLinearEquivOfExactMiddleZero (hA r) (ModuleCat.of T T) (k + 1)
            ⟨fun x y ↦ by rw [Ext.eq_zero_of_projective x, Ext.eq_zero_of_projective y]⟩
            ⟨fun x y ↦ by rw [Ext.eq_zero_of_projective x, Ext.eq_zero_of_projective y]⟩
      let eB : Ext (ModuleCat.of T (D.cyclesSub (r + 1))) (ModuleCat.of T T) (k + 1) ≃ₗ[T]
          Ext (ModuleCat.of T (D.boundariesSub (r + 1))) (ModuleCat.of T T) (k + 1) :=
        (extLinearEquivOfExactRightZero (hB_ex (r + 1)) (ModuleCat.of T T) (k + 1)
          (hHvan (r + 1) (k + 1) (by omega)) (hHvan (r + 1) (k + 2) (by omega))).trans
          (TauCeti.extLinearEquivOfIso T (hB_X1 (r + 1)).symm (Iso.refl _) (k + 1))
      exact eA.symm.trans (eB.trans (ih (r + 1) (by omega) (by omega)))
  let eB1_to_Bm' : Ext (ModuleCat.of T (D.boundariesSub 1)) (ModuleCat.of T T) m' ≃ₗ[T]
      Ext (ModuleCat.of T (D.boundariesSub m')) (ModuleCat.of T T) 1 :=
    (extLinearEquivOfEq (by omega : m' = (m' - 1) + 1)).trans (hdiag (m' - 1) 1 le_rfl (by omega))
  -- Step 5: Identify `Ext¹(B_{m'}, T) ≃ₗ[T] D.cohomSucc (m' + 1)`.
  have : Module.Projective T (D.X (m' + 1)) := by
    have := hfree (m' + 1); infer_instance
  have hker_dm' : LinearMap.ker (D.d m').rangeRestrict = D.cyclesSub (m' + 1) := by
    ext x; simp [ChainCpx.cyclesSub]
  let hBm'_iso : ModuleCat.of T (D.X (m' + 1) ⧸ D.cyclesSub (m' + 1)) ≅
      ModuleCat.of T (D.boundariesSub m') :=
    ((Submodule.quotEquivOfEq _ _ hker_dm'.symm).trans
      (LinearMap.quotKerEquivOfSurjective (D.d m').rangeRestrict
        (D.d m').surjective_rangeRestrict)).toModuleIso
  let eExt1 : Ext (ModuleCat.of T (D.boundariesSub m')) (ModuleCat.of T T) 1 ≃ₗ[T]
      ((D.cyclesSub (m' + 1) →ₗ[T] T) ⧸ LinearMap.range
        (LinearMap.lcomp T T (D.cyclesSub (m' + 1)).subtype :
          (D.X (m' + 1) →ₗ[T] T) →ₗ[T] (D.cyclesSub (m' + 1) →ₗ[T] T))) :=
    (TauCeti.extLinearEquivOfIso T hBm'_iso.symm (Iso.refl _) 1).trans
      (homCokernelSubtypeEquivExt (D.cyclesSub (m' + 1))).symm
  -- Identify `Hom(Z_{m'+1}, T) ≃ₗ[T] Hom(B_{m'+1}, T)` using `Hom(H_{m'+1}, T) = 0` and
  -- `Ext¹(H_{m'+1}, T) = 0` (since `m' + 1 ≥ 2`).
  have hHomH_van : ∀ k, ∀ φ : D.homol k →ₗ[T] T, φ = 0 := fun k φ ↦ by
    have h0 := hHvan k 0 (by omega)
    let e0 : (D.homol k →ₗ[T] T) ≃ₗ[T] Ext (ModuleCat.of T (D.homol k)) (ModuleCat.of T T) 0 :=
      (Ext.linearEquiv₀.trans ModuleCat.homLinearEquiv).symm
    exact e0.injective (Subsingleton.elim _ _)
  have hHomZm : Function.Bijective
      (LinearMap.lcomp T T (inclB (m' + 1)) :
        (D.cyclesSub (m' + 1) →ₗ[T] T) →ₗ[T] (D.boundariesSub (m' + 1) →ₗ[T] T)) := by
    constructor
    · rw [injective_iff_map_eq_zero]
      intro φ hφ
      have hdesc : LinearMap.ker (projH (m' + 1)) ≤ LinearMap.ker φ := fun x hx ↦ by
        rw [hB_ker (m' + 1)] at hx
        obtain ⟨y, rfl⟩ := hx
        exact LinearMap.congr_fun hφ y
      let ψ : D.homol (m' + 1) →ₗ[T] T :=
        (Submodule.liftQ _ φ hdesc).comp
          (LinearMap.quotKerEquivOfSurjective (projH (m' + 1))
            (hprojH_surj (m' + 1))).symm.toLinearMap
      have hψ0 : ψ = 0 := hHomH_van (m' + 1) ψ
      ext x
      have hx := LinearMap.congr_fun hψ0 (projH (m' + 1) x)
      have hval : ψ (projH (m' + 1) x) = φ x := by
        simp only [ψ, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        have hq : (LinearMap.quotKerEquivOfSurjective (projH (m' + 1))
            (hprojH_surj (m' + 1))).symm (projH (m' + 1) x) = Submodule.Quotient.mk x := by
          apply (LinearMap.quotKerEquivOfSurjective (projH (m' + 1))
            (hprojH_surj (m' + 1))).injective
          simp
        rw [hq, Submodule.liftQ_apply]
      rw [← hval, hx]
      rfl
    · intro ψ
      let S := (projH (m' + 1)).shortComplexKer
      let fψ : S.X₁ ⟶ ModuleCat.of T T :=
        (hB_X1 (m' + 1)).inv ≫ ModuleCat.ofHom ψ
      have h1 : Subsingleton (Ext (ModuleCat.of T (D.homol (m' + 1))) (ModuleCat.of T T) 1) :=
        hHvan (m' + 1) 1 (by omega)
      have hkill : Ext.precompOfLinear (hB_ex (m' + 1)).extClass T (ModuleCat.of T T)
          (add_comm 1 0) (Ext.mk₀ fψ) = 0 := Subsingleton.elim _ _
      obtain ⟨e, he⟩ := (TauCeti.exact_precompOfLinear₁ T (hB_ex (m' + 1)) (ModuleCat.of T T)
        0 1 (add_comm 1 0) (Ext.mk₀ fψ)).mp hkill
      refine ⟨(Ext.linearEquiv₀ (R := T) e).hom, ?_⟩
      have he' : S.f ≫ Ext.linearEquiv₀ (R := T) e = fψ := by
        apply (Ext.linearEquiv₀ (R := T)).symm.injective
        change Ext.mk₀ (S.f ≫ Ext.linearEquiv₀ (R := T) e) = Ext.mk₀ fψ
        rw [← Ext.mk₀_comp_mk₀]
        have he0 : Ext.mk₀ (Ext.linearEquiv₀ (R := T) e) = e :=
          (Ext.linearEquiv₀ (R := T)).symm_apply_apply e
        rw [he0]
        exact he
      ext ⟨y, hy⟩
      have hval := congrArg (fun g : S.X₁ ⟶ ModuleCat.of T T ↦
        g.hom ((hB_X1 (m' + 1)).hom.hom ⟨y, hy⟩)) he'
      have hinv : (hB_X1 (m' + 1)).inv.hom ((hB_X1 (m' + 1)).hom.hom ⟨y, hy⟩) = ⟨y, hy⟩ := by
        simp
      have hsf : S.f.hom ((hB_X1 (m' + 1)).hom.hom ⟨y, hy⟩) = inclB (m' + 1) ⟨y, hy⟩ := by
        simp [S, hB_X1, inclB]
      change (Ext.linearEquiv₀ (R := T) e).hom (inclB (m' + 1) ⟨y, hy⟩) = ψ ⟨y, hy⟩
      rw [← hsf]
      simpa [fψ, hinv] using hval
  let eZmBm : (D.cyclesSub (m' + 1) →ₗ[T] T) ≃ₗ[T] (D.boundariesSub (m' + 1) →ₗ[T] T) :=
    LinearEquiv.ofBijective _ hHomZm
  -- Next, `Hom(B_{m'+1}, T) ≃ₗ[T] ker (D.dualD (m' + 2))` because `Hom(H_{m'+2}, T) = 0`.
  let eBmKer : (D.boundariesSub (m' + 1) →ₗ[T] T) ≃ₗ[T]
      LinearMap.ker (D.dualD (m' + 2)) :=
    { toFun := fun φ ↦ ⟨φ.comp (D.d (m' + 1)).rangeRestrict, by
        ext x
        change φ ⟨D.d (m' + 1) (D.d (m' + 2) x), _⟩ = 0
        have hz : (⟨D.d (m' + 1) (D.d (m' + 2) x), ⟨D.d (m' + 2) x, rfl⟩⟩ :
            D.boundariesSub (m' + 1)) = 0 := Subtype.ext (D.d_d (m' + 1) x)
        rw [hz, map_zero]⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp
      invFun := fun f ↦
        (Submodule.liftQ (LinearMap.ker (D.d (m' + 1)).rangeRestrict) f.val (fun x hx ↦ by
          have hxker : x ∈ LinearMap.ker (D.d (m' + 1)) := by simpa using hx
          let ψ : D.homol (m' + 2) →ₗ[T] T :=
            Submodule.liftQ _ (f.val.comp (LinearMap.ker (D.d (m' +
                1))).subtype) fun ⟨y, _⟩ hmem ↦ by
              obtain ⟨z, hz⟩ := hmem
              change D.d (m' + 2) z = y at hz
              change f.val y = 0
              rw [← hz]
              exact LinearMap.congr_fun (LinearMap.mem_ker.mp f.property) z
          have hψ0 : ψ = 0 := hHomH_van (m' + 2) ψ
          exact LinearMap.congr_fun hψ0 (Submodule.Quotient.mk ⟨x, hxker⟩))).comp
          (LinearMap.quotKerEquivOfSurjective (D.d (m' + 1)).rangeRestrict
            (D.d (m' + 1)).surjective_rangeRestrict).symm.toLinearMap
      left_inv := fun φ ↦ by
        ext ⟨_, x, rfl⟩
        dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        have hq : (LinearMap.quotKerEquivOfSurjective (D.d (m' + 1)).rangeRestrict
            (D.d (m' + 1)).surjective_rangeRestrict).symm ((D.d (m' + 1)).rangeRestrict x) =
            Submodule.Quotient.mk x := by
          apply (LinearMap.quotKerEquivOfSurjective (D.d (m' + 1)).rangeRestrict
            (D.d (m' + 1)).surjective_rangeRestrict).injective
          simp
        exact (congrArg _ hq).trans (Submodule.liftQ_apply _ _ _)
      right_inv := fun f ↦ by
        ext x
        dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
        have hq : (LinearMap.quotKerEquivOfSurjective (D.d (m' + 1)).rangeRestrict
            (D.d (m' + 1)).surjective_rangeRestrict).symm ((D.d (m' + 1)).rangeRestrict x) =
            Submodule.Quotient.mk x := by
          apply (LinearMap.quotKerEquivOfSurjective (D.d (m' + 1)).rangeRestrict
            (D.d (m' + 1)).surjective_rangeRestrict).injective
          simp
        exact (congrArg _ hq).trans (Submodule.liftQ_apply _ _ _) }
  let eTop : (D.cyclesSub (m' + 1) →ₗ[T] T) ≃ₗ[T] LinearMap.ker (D.dualD (m' + 2)) :=
    eZmBm.trans eBmKer
  have hsub_top :
      (LinearMap.range (LinearMap.lcomp T T (D.cyclesSub (m' + 1)).subtype :
        (D.X (m' + 1) →ₗ[T] T) →ₗ[T] (D.cyclesSub (m' + 1) →ₗ[T] T))).map eTop.toLinearMap =
      Submodule.comap (LinearMap.ker (D.dualD (m' + 2))).subtype
        (LinearMap.range (D.dualD (m' + 1))) := by
    ext f
    simp only [Submodule.mem_map, LinearMap.mem_range, Submodule.mem_comap,
      LinearEquiv.coe_toLinearMap]
    constructor
    · rintro ⟨_, ⟨h, rfl⟩, rfl⟩
      exact ⟨h, rfl⟩
    · rintro ⟨h, hh⟩
      refine ⟨(LinearMap.lcomp T T (D.cyclesSub (m' + 1)).subtype) h, ⟨h, rfl⟩, ?_⟩
      ext x
      exact LinearMap.congr_fun hh x
  let eQuotCohom : ((D.cyclesSub (m' + 1) →ₗ[T] T) ⧸ LinearMap.range
        (LinearMap.lcomp T T (D.cyclesSub (m' + 1)).subtype :
          (D.X (m' + 1) →ₗ[T] T) →ₗ[T] (D.cyclesSub (m' + 1) →ₗ[T] T))) ≃ₗ[T]
      D.cohomSucc (m' + 1) :=
    quotEquivOfLinearEquiv eTop _ _ hsub_top
  exact eH1.trans (eB1_to_Bm'.trans (eExt1.trans eQuotCohom))

/-- **Dimension shifting for finite-length homology**: if `D : ChainCpx T` is a complex of finite
free modules over a regular local ring `T` of dimension `m ≥ 2` such that every homology `D.homol n`
is supported at `maximalIdeal T`, then `Extᵐ_T(H₁(D), T) ≃ₗ[T] H^{m+1}(Hom_T(D, T))`. -/
noncomputable def extMaxEquivCohomSucc [IsRegularLocalRing T]
    {m : ℕ} (hm : ringKrullDim T = m) (hm2 : 2 ≤ m)
    (D : ChainCpx T) (hfin : ∀ n, Module.Finite T (D.X n))
    (hfree : ∀ n, Module.Free T (D.X n))
    (hsupp : ∀ n, maximalIdeal T ≤ (Module.annihilator T (D.homol n)).radical) :
    Ext (ModuleCat.of T (D.homol 1)) (ModuleCat.of T T) m ≃ₗ[T] D.cohomSucc m :=
  match m, hm, hm2 with
  | 0, _, hm2 => by omega
  | _ + 1, hm, hm2 => extMaxEquivCohomSuccAux hm hm2 D hfin hfree hsupp

/-- **Null-homotopy annihilation lemma**: if `L` is a finite module over a regular local ring `T`
of dimension `m ≥ 1` with `Ext^p_T(L, T) = 0` for all `p < m`, and `a : T` annihilates
`Ext^m_T(L, T)`, then `a` annihilates `L`. -/
lemma annihilates_of_annihilates_extMax [IsRegularLocalRing T]
    {m : ℕ} (hm : ringKrullDim T = m) (hm1 : 1 ≤ m)
    {L : Type u} [AddCommGroup L] [Module T L] [Module.Finite T L]
    (hvan : ∀ p < m, Subsingleton (Ext (ModuleCat.of T L) (ModuleCat.of T T) p))
    {a : T} (ha : ∀ e : Ext (ModuleCat.of T L) (ModuleCat.of T T) m, a • e = 0) :
    ∀ x : L, a • x = 0 := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  obtain ⟨P, ε, hPfin, hPfree, hPsub, hεsurj, hεker, hPex⟩ :=
    exists_finiteFreeResolution hm L
  have hPproj : ∀ n, Module.Projective T (P.X n) := fun n ↦ by
    have := hPfree n; infer_instance
  have hDualProj : ∀ n, Module.Projective T (P.X n →ₗ[T] T) := fun n ↦ by
    have := hPfin n
    have := hPfree n
    have : Module.Free T (P.X n →ₗ[T] T) :=
      Module.Free.of_basis (Module.Free.chooseBasis T (P.X n)).dualBasis
    infer_instance
  -- Step 1: `dualD 0` is injective (since `Hom(L, T) = 0`).
  have hd0_inj : Function.Injective (P.dualD 0) := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have hdesc : LinearMap.ker ε ≤ LinearMap.ker f := fun x hx ↦ by
      obtain ⟨y, rfl⟩ := hεker ▸ hx
      exact LinearMap.mem_ker.mpr (LinearMap.congr_fun hf y)
    let g : L →ₗ[T] T :=
      (Submodule.liftQ (LinearMap.ker ε) f hdesc).comp
        (LinearMap.quotKerEquivOfSurjective ε hεsurj).symm.toLinearMap
    have hg0 : g = 0 := by
      have h0 := hvan 0 (by omega)
      let e0 : (L →ₗ[T] T) ≃ₗ[T] Ext (ModuleCat.of T L) (ModuleCat.of T T) 0 :=
        (Ext.linearEquiv₀.trans ModuleCat.homLinearEquiv).symm
      exact e0.injective (Subsingleton.elim _ _)
    ext x
    have hx := LinearMap.congr_fun hg0 (ε x)
    have hge : g (ε x) = f x := by
      change Submodule.liftQ (LinearMap.ker ε) f hdesc
        ((LinearMap.quotKerEquivOfSurjective ε hεsurj).symm (ε x)) = f x
      have : (LinearMap.quotKerEquivOfSurjective ε hεsurj).symm (ε x) =
          Submodule.Quotient.mk x := by
        apply (LinearMap.quotKerEquivOfSurjective ε hεsurj).injective
        simp
      rw [this, Submodule.liftQ_apply]
    simpa [hge] using hx
  -- Step 2: `ker (dualD (k + 1)) = range (dualD k)` for `k < m'`.
  have hDualEx : ∀ k < m', LinearMap.ker (P.dualD (k + 1)) = LinearMap.range (P.dualD k) := by
    intro k hk
    have hsub : Subsingleton (P.cohomSucc k) :=
      (cohomSuccEquivExt ε hPproj hεsurj hεker hPex k).toEquiv.subsingleton_congr.mpr
        (hvan (k + 1) (by omega))
    refine le_antisymm ?_ (fun f ⟨g, hg⟩ ↦ by
      rw [LinearMap.mem_ker, ← hg]
      exact LinearMap.congr_fun (P.dualD_comp k) g)
    intro f hf
    have h0 : (Submodule.Quotient.mk ⟨f, hf⟩ : P.cohomSucc k) = 0 := Subsingleton.elim _ _
    exact Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero _).mp h0)
  -- Step 3: `a • f ∈ range (dualD m')` for all `f : P.X (m' + 1) →ₗ[T] T`.
  have hTopKill : ∀ f : P.X (m' + 1) →ₗ[T] T, a • f ∈ LinearMap.range (P.dualD m') := by
    intro f
    have hfker : f ∈ LinearMap.ker (P.dualD (m' + 1)) := by
      ext x
      have : Subsingleton (P.X (m' + 2)) := hPsub (m' + 2) (by omega)
      change f (P.d (m' + 1) x) = 0
      rw [Subsingleton.elim x 0, map_zero, map_zero]
    let eM := cohomSuccEquivExt ε hPproj hεsurj hεker hPex m'
    have h0 : a • (Submodule.Quotient.mk ⟨f, hfker⟩ : P.cohomSucc m') = 0 := by
      apply eM.injective
      rw [map_smul, map_zero]
      exact ha _
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h0
    exact h0
  -- Lifting lemma for maps out of projective duals.
  have hlift : ∀ {A B Q : Type u} [AddCommGroup A] [Module T A] [AddCommGroup B] [Module T B]
      [AddCommGroup Q] [Module T Q] [Module.Projective T Q]
      (f : A →ₗ[T] B) (g : Q →ₗ[T] B), LinearMap.range g ≤ LinearMap.range f →
      ∃ s : Q →ₗ[T] A, f.comp s = g := by
    intro A B Q _ _ _ _ _ _ _ f g hle
    obtain ⟨s, hs⟩ := Module.projective_lifting_property f.rangeRestrict
      (g.codRestrict _ fun x ↦ hle ⟨x, rfl⟩) f.surjective_rangeRestrict
    exact ⟨s, LinearMap.ext fun x ↦ congrArg Subtype.val (LinearMap.congr_fun hs x)⟩
  -- Step 4: Backward homotopy down from `j = m'` to `j = 0`, parameterized cleanly by `j + k = m'`.
  have hback : ∀ (k j : ℕ), j + k = m' →
      ∃ s : (P.X (j + 1) →ₗ[T] T) →ₗ[T] (P.X j →ₗ[T] T),
        ∀ f : P.X j →ₗ[T] T, P.dualD j (s (P.dualD j f)) = P.dualD j (a • f) := by
    intro k
    induction k with
    | zero =>
      intro j hj
      have hjm : j = m' := by omega
      subst hjm
      have := hDualProj (j + 1)
      have hle : LinearMap.range (a • LinearMap.id :
          (P.X (j + 1) →ₗ[T] T) →ₗ[T] (P.X (j + 1) →ₗ[T] T)) ≤ LinearMap.range (P.dualD j) := by
        rintro _ ⟨f, rfl⟩
        exact hTopKill f
      obtain ⟨s, hs⟩ := hlift (P.dualD j) (a • LinearMap.id) hle
      refine ⟨s, fun f ↦ ?_⟩
      simpa [map_smul] using LinearMap.congr_fun hs (P.dualD j f)
    | succ k ih =>
      intro j hj
      obtain ⟨s_prev, hs_prev⟩ := ih (j + 1) (by omega)
      let diff : (P.X (j + 1) →ₗ[T] T) →ₗ[T] (P.X (j + 1) →ₗ[T] T) :=
        a • LinearMap.id - s_prev.comp (P.dualD (j + 1))
      have hdiff_ker : LinearMap.range diff ≤ LinearMap.range (P.dualD j) := by
        rintro _ ⟨f, rfl⟩
        rw [← hDualEx j (by omega), LinearMap.mem_ker]
        change P.dualD (j + 1) (a • f - s_prev (P.dualD (j + 1) f)) = 0
        rw [map_sub, hs_prev f, sub_self]
      have := hDualProj (j + 1)
      obtain ⟨s, hs⟩ := hlift (P.dualD j) diff hdiff_ker
      refine ⟨s, fun f ↦ ?_⟩
      have hcalc : P.dualD j (s (P.dualD j f)) =
          a • P.dualD j f - s_prev (P.dualD (j + 1) (P.dualD j f)) :=
        LinearMap.congr_fun hs (P.dualD j f)
      have h0 : P.dualD (j + 1) (P.dualD j f) = 0 := LinearMap.congr_fun (P.dualD_comp j) f
      rw [h0, map_zero, sub_zero, ← map_smul] at hcalc
      exact hcalc
  obtain ⟨s, hs⟩ := hback m' 0 (by omega)
  have hs_eq : ∀ f : P.X 0 →ₗ[T] T, s (f.comp (P.d 0)) = a • f := fun f ↦
    hd0_inj (hs f)
  -- Step 5: Dualize `s ∘ d_0^* = a • id` using finite bases of `P.X 0` and `P.X 1`.
  have := hPfin 1
  have := hPfree 1
  have := hPfree 0
  let b₁ := Module.Free.chooseBasis T (P.X 1)
  let b₀ := Module.Free.chooseBasis T (P.X 0)
  have hax_mem : ∀ y : P.X 0, a • y ∈ LinearMap.range (P.d 0) := fun y ↦ by
    refine ⟨∑ i, (s (b₁.coord i) y) • b₁ i, ?_⟩
    apply b₀.ext_elem
    intro j
    let f : P.X 0 →ₗ[T] T := b₀.coord j
    have hdecomp : f.comp (P.d 0) = ∑ i, (f (P.d 0 (b₁ i))) • b₁.coord i := by
      ext z
      change f (P.d 0 z) = (∑ i, (f (P.d 0 (b₁ i))) • b₁.coord i) z
      conv_lhs => rw [← b₁.sum_repr z]
      rw [map_sum, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [map_smul, smul_eq_mul, mul_comm]
    have heval := LinearMap.congr_fun (hs_eq f) y
    rw [hdecomp, map_sum] at heval
    simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at heval
    change f (P.d 0 (∑ i, (s (b₁.coord i) y) • b₁ i)) = f (a • y)
    rw [map_sum, map_sum]
    simp only [map_smul, smul_eq_mul] at heval ⊢
    rw [← heval]
    refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  intro x
  obtain ⟨y, rfl⟩ := hεsurj x
  obtain ⟨z, hz⟩ := hax_mem y
  rw [← map_smul, ← hz]
  exact LinearMap.mem_ker.mp (hεker ▸ ⟨z, rfl⟩)

end ExtBridgeAndDualization

end RingTheory
