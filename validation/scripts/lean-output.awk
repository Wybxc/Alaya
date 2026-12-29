# A Lean compiler panic has been observed with a zero process exit code.
# Keep the original stream visible and make the pipeline fail in that case.
{ print; fflush() }
/(^|[[:space:]])PANIC at / { panic = 1 }
END { if (panic) exit 1 }
