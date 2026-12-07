# Figures

![The maximum and the threshold network seen from above: they share the blue faces, and the network has two extra orange walls.](false_bottom.png)

The figure in *The false bottom* of [the article](../docs/ARTICLE.md): the maximum and the threshold network \(F_L\) over the \((x_2,x_4)\)-plane, with \(x_1=x_3=1\) and \(L=-1\), seen from above. Each face is labelled with its height. [SVG](false_bottom.svg) · [PDF](false_bottom.pdf).

[src/false_bottom.py](src/false_bottom.py) draws it from the closed forms and checks every face against them before drawing.

![A (2,2) network that is the identity on a sample and has a backdoor between the sample points, with its weights.](identity_backdoor.png)

The figure in *The same trick in a smaller box*: a \((2,2)\) network that equals \(x\) on the sample points and has value \(6\) and slope \(-1\) at \(z=0\), between them, next to its weights. [SVG](identity_backdoor.svg) · [PDF](identity_backdoor.pdf).

[src/identity_backdoor.py](src/identity_backdoor.py) computes the weights from the construction in the article, checks both claims about the network, and draws it; with `--gif` it also writes [identity_backdoor.gif](identity_backdoor.gif), in which the sample closes in on \(z\) and the weights follow.
