import KempeClawFreeProofs.Protected.DirectPathModel

namespace KempeClawFreeProofs.Protected.DirectPaths.Cert

/-- One constant-size bare-gate path, checked in both directions. -/
theorem checked_or011_010 (rev : Bool) : Certificate .or011_010 rev := by
  cases rev <;> constructor <;> decide

end KempeClawFreeProofs.Protected.DirectPaths.Cert
