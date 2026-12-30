#!/bin/sh
set -eu

workflow=macos-release.yml

tag=$(gh release view --json tagName --jq .tagName)
archives=$(gh release view "$tag" --json assets \
    --jq '[.assets[].name | select(endswith("-apple-darwin.tar.gz.sha256"))] | length')
if [ "$archives" -ge 2 ]; then
    echo "retry-macos: $tag has both macOS binaries"
    exit 0
fi

run=$(gh run list --workflow "$workflow" --limit 1 --json databaseId --jq '.[].databaseId')
if [ -n "$run" ]; then
    status=$(gh run view "$run" --json status --jq .status)
    if [ "$status" != completed ]; then
        echo "retry-macos: run $run is under way"
        exit 0
    fi
    failed=$(gh run view "$run" --json jobs \
        --jq '[.jobs[] | select(.conclusion == "failure")] | length')
    if [ "$failed" -gt 0 ]; then
        echo "retry-macos: run $run failed on a machine, so another try does not help"
        exit 0
    fi
fi

gh workflow run "$workflow" -f tag="$tag"
echo "retry-macos: started the macOS binaries of $tag again"
