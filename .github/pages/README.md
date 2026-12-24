# WAFER layout index

[GitHub Pages](https://jordanhorwich.com/WAFER/) lists one entry per
`targets/*/info.yaml`. Each entry shows a thumbnail of the submitted layout,
links to the proof at the same revision, offers a GDS download and opens
the Tiny Tapeout viewer with the correct process and OASIS file.

The [SKY 27a workflow](../workflows/sky27a.yaml) builds the whole site
after the SKY layout comparison, precheck and gate test pass. It waits
for the [IHP workflow](../workflows/ihp27a.yaml) on the same event and
branch head, then downloads that successful run’s artifacts. Both
submissions must identify the same commit, including the test merge on
a pull request. Only a push to the default branch can deploy.
Manual placement and routing runs never change the site.

- [SKY 27a](https://jordanhorwich.com/WAFER/sky27a/) uses `sky130A`.
- [IHP 27a](https://jordanhorwich.com/WAFER/ihp27a/) uses `ihp-sg13cmos5l`.
- Existing links to `tinytapeout.oas`, `tinytapeout.gds` and
  `gds_render.png` at the site root still serve SKY 27a.

## Local preview

Use Python 3.12. From the repository root, download the `tt_submission`
and `gds_render` artifacts from a successful run of each target at the
same revision as your checkout. Unzip both in `build/versions/<target>/`.
For example, `build/versions/sky27a/` should contain `info.yaml`,
`gds_render.png` and a `tt_submission/` directory.

```sh
python3 -m pip install -r .github/pages/requirements.txt
python3 -B .github/pages/test_build.py
python3 -B .github/pages/build.py build/versions build/preview/WAFER
python3 -m http.server --bind 127.0.0.1 --directory build/preview
```

Open [the local index](http://127.0.0.1:8000/WAFER/). Use a fresh output
directory on each run. CI checks each submission against `GITHUB_SHA`.
Without that environment variable, previews still check the project
metadata, process and exact GDS against the checkout. The external 3D
viewer needs a publicly reachable model with cross-origin access.

## Another target

Add its directory, display name, PDK and process to `VERSIONS` in
[build.py](build.py). Stage its checked artifacts alongside the other
versions in the `site` job. An unlisted target or a missing submission
fails the build so a partial index cannot replace the published site.
