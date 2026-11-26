#!/bin/sh
# Simulates a hung portfolio: a "worker" child and a main process that never
# return. The hammer's wall-clock deadline must kill both.
sleep 600 &
sleep 600
