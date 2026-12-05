# The exact stopped-process residence formula for PC-677

Stopped-process derivation for the exact residence formula

The stationary milestone record uses physical time. Start the lifted process \((X,H)\) at \((c,i)\) in the continuation strip \((c-a,c+a)\). Let \(\tau\) be the first exit and let \(\ell\) be the last center visit before \(\tau\). For a side \(s\in\{-1,1\}\) and terminal sheet \(j\), the continuation matrix is
\[
V_s(q,\lambda)_{ij}
=\mathbf E_{c,i}\!\left[
  e^{-q\ell-\lambda(\tau-\ell)}\,
  \mathbf 1_{\{X_\tau=c+s a,\ H_\tau=j\}}
\right].
\]
The discounts \(q,\lambda\) and the constant diffusivity \(D\) are positive. The sheet drifts are constant and the switching rates are continuous, nonnegative, and bounded. The theorem uses the canonical Poisson-driven process for these coefficients. The absolute first-leg event intensity enters through the separate entrance flux. First-leg flux source (`PC677ActualOrientedSplitFlux.lean` in the strict positive-rate archive)

## Exact renewal at positive band width

Fix \(0<\epsilon<a\). Move the split clock to the first hit of \(c-\epsilon\) or \(c+\epsilon\) after the last center visit. Call this split \(\ell_\epsilon\) and the regularized matrix \(F_\epsilon\). Restart the path at the first exit from the small band, an ordinary stopping time. The remaining readout uses the same fixed physical center, and the restart removes the elapsed residence discount. The next stop is the first endpoint of the occupied half-strip. A center return charges residence until the stop and restarts at \(c\) in the actual return sheet. An outer exit awards the terminal indicator and charges travel from the small-band exit.

Write \(B_\epsilon^\pm\) for the discounted first small-band side matrices, \(C_\epsilon^\pm\) for the residence-discounted half-strip center returns, and \(S_\epsilon^s\) for the successful half-strip exit discounted by \(\lambda\). The two restarted expectations give
\[
F_\epsilon=(B_\epsilon^-C_\epsilon^-+B_\epsilon^+C_\epsilon^+)F_\epsilon+
 B_\epsilon^s S_\epsilon^s .
\]
The identity follows from pathwise splits and strong Markov restart at the two stopped trials. Matrix multiplication pairs the corresponding intermediate sheets. Entries are in \([0,1]\), so the same equation holds for the real matrices. Stopped renewal (`PC677ResidenceRegularRenewal.lean` in the strict positive-rate archive) · Nonnegative matrix equation (`PC677ResidenceTrialMatrixRenewal.lean` in the strict positive-rate archive) · Real matrix equation (`PC677ResidenceTrialFiniteMatrices.lean` in the strict positive-rate archive)

## Take the band width to zero

The first-exit estimates give \(B_\epsilon^\pm\to I/2\) and
\[
\epsilon^{-1}\bigl[I-(B_\epsilon^-+B_\epsilon^+)\bigr]\longrightarrow0.
\]
At the center, the return profiles take the identity boundary data and the successful profiles take zero. Their inward derivatives into the left and right intervals are \(N_-(q),N_+(q)\) and \(U_s(\lambda)\), respectively. Thus
\[
\epsilon^{-1}(C_\epsilon^\pm-I)\longrightarrow N_\pm(q),\qquad
\epsilon^{-1}S_\epsilon^s\longrightarrow U_s(\lambda).
\]
Canonical path regularity and bounded convergence give \(F_\epsilon\to V_s\) entrywise. Separate the total first-band deficit from the two return deficits and pass to the limit in the actual renewal equation. This gives
\[
J(q)V_s(q,\lambda)=U_s(\lambda),\qquad J(q)=-N_-(q)-N_+(q).
\]
Band and half-strip limits (`PC677ResidenceBandTranslation.lean` in the strict positive-rate archive) · Exact kernel convergence (`PC677FixedCenterBandLimit.lean` in the strict positive-rate archive) · Derivative balance (`PC677ActualResidenceDerivativeBalance.lean` in the strict positive-rate archive)

If \(J(q)g=0\), the half-strip solutions with center data \(g\) and zero outer data join to a solution of the killed switching equation on the entire strip. The derivative condition gives first-order matching. The differential equation and continuity of its coefficients give second-order matching. The positive-discount maximum argument makes the joined zero-boundary solution vanish and yields \(g=0\). Consequently
\[
V_s(q,\lambda)=J(q)^{-1}U_s(\lambda).
\]
The Lean theorem uses the same half-strip profiles as the renewal. Its existence form supplies the Dirichlet basis profiles from the coefficients. Nonsingularity for the actual profiles (`PC677ActualResidenceCenterJump.lean` in the strict positive-rate archive) · Exact central inverse (`PC677ActualResidenceCentralInverse.lean` in the strict positive-rate archive)

## Role in the dissipation proof

For a straight oriented path, the first entrance derivative transports separate basis columns for the arrival sheet. Summing the terminal sheet at the last endpoint gives the actual rooted moment \(D\,\rho^\top F'(0)J(q)^{-1}U_s(\lambda)\mathbf 1\), where \(\rho\) is the stationary sheet density at the first milestone. The formula preserves the absolute event intensity. The three factors have separate entire numerators and denominators on the positive real tails, with the first travel discount above the proposal rate. In the drifted scalar reference the derivatives are explicit hyperbolic functions, and the stationary intensity with a uniform circle marginal and fair sheet is checked per oriented edge. Actual rooted product (`PC677ActualStraightSplitCentralProduct.lean` in the strict positive-rate archive) · Actual straight continuation fractions (`PC677ActualStraightEntire.lean` in the strict positive-rate archive) · Reference edge flux (`PC677ActualReferenceSplitFlux.lean` in the strict positive-rate archive)

The common-center gauge formulas identify the physical endpoint and center derivatives with the associated fundamental-matrix values. The derivatives of the two oppositely oriented drift gauges cancel in the center sum. The complex fundamental solves the sine and cosine integral equations used in the band analysis.

The matched three-slot assembly is in the main proof. [Completed proof](../proof.md#3-independent-high-frequency-bands)
