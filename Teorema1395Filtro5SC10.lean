import Mathlib.Data.ZMod.Basic
import Lean.Elab.Tactic.Omega

namespace MILO.SC10Mod5y7

private theorem periodo {R : Type*} [Monoid R] (u : R) (n m : ℕ) (hm : u ^ m = 1) :
    u ^ n = u ^ (n % m) := by
  calc
    u ^ n = u ^ (m * (n / m) + n % m) := congrArg (u ^ ·) (by have := Nat.mod_add_div n m; omega)
    _ = _ := by rw [pow_add, pow_mul, hm, one_pow, one_mul]

/-- Teorema #1395 del Índice Maestro de MILO (`filtro5`, Sección 8.108,
    `FORMAL_N3/SC10Mod5y7_8_108.lean`, líneas 26–37). -/
theorem filtro5 (x : ℤ) (h b c : ℕ) (hh : h % 2 = 1)
    (eqn : x ^ 2 + 181 ^ (4 * c) = (13 : ℤ) ^ h * 17 ^ (2 * b)) : (h + 2 * b) % 4 = 3 := by
  have H := congrArg (Int.castRingHom (ZMod 5)) eqn
  simp only [map_add, map_mul, map_pow, Int.coe_castRingHom] at H
  change (x : ZMod 5) ^ 2 + (181 : ZMod 5) ^ (4 * c) = (13 : ZMod 5) ^ h * 17 ^ (2 * b) at H
  rw [show (181 : ZMod 5) = 1 by decide, one_pow, pow_mul (17 : ZMod 5),
      periodo (13 : ZMod 5) h 4 (by decide), periodo ((17 : ZMod 5) ^ 2) b 2 (by decide)] at H
  have tab := (by decide : ∀ (z : ZMod 5) (j : Fin 4) (k : Fin 2),
    j.val % 2 = 1 → z ^ 2 + 1 = 13 ^ j.val * (17 ^ 2) ^ k.val → (j.val + 2 * k.val) % 4 = 3)
    (x : ZMod 5) ⟨h % 4, by omega⟩ ⟨b % 2, by omega⟩ (by change h % 4 % 2 = 1; omega) H
  change (h % 4 + 2 * (b % 2)) % 4 = 3 at tab
  omega

#print axioms filtro5

end MILO.SC10Mod5y7
