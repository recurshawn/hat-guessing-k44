import K44Fast

/-!
# The four finite checks, run by `native_decide`

These run the natively compiled functions of `K44Fast`. `allOK` takes about six minutes.
-/

namespace K44Fast

theorem rowsOK_true : rowsOK () = true := by native_decide
theorem dpOK_true : dpOK () = true := by native_decide
theorem colsOK_true : colsOK () = true := by native_decide
theorem allOK_true : allOK () = true := by native_decide

end K44Fast
