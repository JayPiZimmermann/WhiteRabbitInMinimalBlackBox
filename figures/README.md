# Article figure drafts

These are deterministic evaluations and diagrams of explicit constructions. They are illustrations, not numerical proof searches. SVG and PDF files are available beside each PNG; the scripts in `src/` reproduce them on an allocated VCA-CPU node.

Start with the moving threshold, then the sample-free region and capped ramps. The prescribed-jet example shows the resulting local plane. The identity and circuit are useful for the proof appendix; the fiber slice belongs beside the explanation of parameter redundancy.

## The identity

![Adding the ReLU correction to the baseline produces the pairwise maximum.](01_max_identity.png)

With \(b\) fixed, \(\sigma(a-b)\) supplies exactly the amount by which \(a\) exceeds \(b\). The right panel shows height contours and the crease \(a=b\). [SVG](01_max_identity.svg) · [PDF](01_max_identity.pdf).

## The actual circuit

![Four first-hidden-layer neurons and two second-hidden-layer neurons implement the shifted finite-data MAX4 construction.](02_threshold_circuit.png)

The biases save the neurons needed to transport unrestricted signed values. The symbols \(A,B\) denote weighted sums, not additional neurons. [SVG](02_threshold_circuit.svg) · [PDF](02_threshold_circuit.pdf).

## Passing every finite exam

![Threshold networks agree at every displayed training input but fail farther down the diagonal.](03_threshold_family.png)

On \(x=(t,t,t,t)\), the target is \(t\) and the threshold network is \(\max(t,L)\). Moving \(L\) left preserves the finite sample and moves the error away. [SVG](03_threshold_family.svg) · [PDF](03_threshold_family.pdf).

## A slice of the empirical fiber

![A threshold direction passes through sheets of function-preserving neuron rescalings.](04_fiber_slice.png)

This is a coordinate picture of a constructed subset inside the 33-parameter space. At a fixed threshold, two displayed positive neuron rescalings preserve the entire function. Changing the threshold changes the function while preserving the finite labels. Four further independent rescalings are omitted. The upstream Lean theorem embeds the full seven-parameter family directly into the empirical fiber; neither the drawing nor the theorem gives the dimension of the complete fiber. [SVG](04_fiber_slice.svg) · [PDF](04_fiber_slice.pdf).

## Prescribing an unseen value and gradient

![The sample-fitting network has a different local plane at the query, with its correction avoiding all four training inputs.](05_prescribed_jet.png)

The input slice is \(x=(1+u,v,-1,-2)\). At the red query, MAX4 equals 1, while the `(6,3)` network equals 4 and is locally \(4-u+v\). The blue inputs retain their exact MAX4 labels. The left panel magnifies the local behavior; the right panel shows the larger input slice. [SVG](05_prescribed_jet.svg) · [PDF](05_prescribed_jet.pdf).

## Adding sample gradients and a query jet

![A four-set inclusion square compares value fibers, sample-jet fibers, and their intersections with one prescribed query jet.](06_jet_fiber_hierarchy.png)

The square shows only the universal set inclusions. The lower cards state two checked, architecture-specific facts: the correct-gradient `(4,2)` fiber retains an embedded seven-parameter threshold-and-rescaling chart, while the `(6,3)` sample-jet fiber still admits the prescribed off-sample jet under the displayed hypotheses. With that query jet fixed, every Gaussian mean squared error \(R>0\) is attainable. Box shape and area are schematic. [SVG](06_jet_fiber_hierarchy.svg) · [PDF](06_jet_fiber_hierarchy.pdf).

## Hiding a different local rule

![A hyperplane through an omitted query avoids the samples, while two capped ramps expose a different affine rule in the query activation region.](07_capped_ramp_geometry.png)

The left panel places the query inside the samples' convex hull: avoiding finitely many points requires no halfspace separation. The right panel shows the checked scalar ramp identities at the actual tied-query specialization \(T=U=4\), \(h=1\), \(y=2\). The pair carrier equals 4 in both outer sample modes and 5 in the central query mode. The cutoff is zero at the sample snapshots and one near the query. The activation words label three selected strict regions; unshaded transitions are not classified. This is a geometric illustration of the gadget, not a plot of the full four-dimensional network or its parameter fiber. [SVG](07_capped_ramp_geometry.svg) · [PDF](07_capped_ramp_geometry.pdf).

Source scripts: [identity and circuit](src/identity_circuit.py), [threshold, fiber slice and jet](src/fiber_badnetwork.py), [sample/query-jet hierarchy](src/jet_fiber_hierarchy.py), and [capped-ramp geometry](src/capped_ramp_geometry.py). No fitting, optimization, or Monte Carlo estimate is used.
