{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.LinCore.VCode.Emit.Straight where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Once.Adequacy.FlatEvents
import qualified MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Machine.Flat
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Type

-- Once.LinCore.VCode.Emit.Straight._.FlatState
d_FlatState_14 a0 = ()
-- Once.LinCore.VCode.Emit.Straight._.fetch
d_fetch_18 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700
d_fetch_18 ~v0 = du_fetch_18
du_fetch_18 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700
du_fetch_18 = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_fetch_306
-- Once.LinCore.VCode.Emit.Straight._.flat-exec-instr
d_flat'45'exec'45'instr_20 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_flat'45'exec'45'instr_20 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_flat'45'exec'45'instr_2502
      (coe v0)
-- Once.LinCore.VCode.Emit.Straight._.flat-step-straight
d_flat'45'step'45'straight_22 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_flat'45'step'45'straight_22 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_flat'45'step'45'straight_1270
      (coe v0)
-- Once.LinCore.VCode.Emit.Straight._.gate-ok
d_gate'45'ok_24 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 -> Bool
d_gate'45'ok_24 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_gate'45'ok_1246 (coe v0)
-- Once.LinCore.VCode.Emit.Straight._.straight-at
d_straight'45'at_26 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_straight'45'at_26 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_straight'45'at_1260 (coe v0)
-- Once.LinCore.VCode.Emit.Straight._.FlatState.falloc
d_falloc_30 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432
d_falloc_30 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v0)
-- Once.LinCore.VCode.Emit.Straight._.FlatState.fclosure
d_fclosure_32 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_fclosure_32 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fclosure_142 (coe v0)
-- Once.LinCore.VCode.Emit.Straight._.FlatState.flink
d_flink_34 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Maybe Integer
d_flink_34 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_flink_144 (coe v0)
-- Once.LinCore.VCode.Emit.Straight._.FlatState.floc
d_floc_36 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_floc_36 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0)
-- Once.LinCore.VCode.Emit.Straight._.FlatState.fpc
d_fpc_38 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Integer
d_fpc_38 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fpc_138 (coe v0)
-- Once.LinCore.VCode.Emit.Straight._.FlatState.fret
d_fret_40 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> [Integer]
d_fret_40 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fret_140 (coe v0)
-- Once.LinCore.VCode.Emit.Straight._.FlatSteps
d_FlatSteps_44 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.VCode.Emit.Straight._.chain-ctrls
d_chain'45'ctrls_54 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486 ->
  Integer
d_chain'45'ctrls_54 ~v0 = du_chain'45'ctrls_54
du_chain'45'ctrls_54 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486 ->
  Integer
du_chain'45'ctrls_54 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.Adequacy.FlatEvents.du_chain'45'ctrls_1048 v4
-- Once.LinCore.VCode.Emit.Straight._.ctrl-of
d_ctrl'45'of_58 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  Integer
d_ctrl'45'of_58 ~v0 = du_ctrl'45'of_58
du_ctrl'45'of_58 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  Integer
du_ctrl'45'of_58
  = coe MAlonzo.Code.Once.Adequacy.FlatEvents.du_ctrl'45'of_1030
-- Once.LinCore.VCode.Emit.Straight.At
d_At_60 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] -> ()
d_At_60 = erased
-- Once.LinCore.VCode.Emit.Straight.fetch-++ˡ
d_fetch'45''43''43''737'_80 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fetch'45''43''43''737'_80 = erased
-- Once.LinCore.VCode.Emit.Straight.fetch-++ʳ
d_fetch'45''43''43''691'_112 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fetch'45''43''43''691'_112 = erased
-- Once.LinCore.VCode.Emit.Straight.At-++ˡ
d_At'45''43''43''737'_142 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_At'45''43''43''737'_142 = erased
-- Once.LinCore.VCode.Emit.Straight.At-++ʳ
d_At'45''43''43''691'_168 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_At'45''43''43''691'_168 = erased
-- Once.LinCore.VCode.Emit.Straight.At-∷
d_At'45''8759'_196 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_At'45''8759'_196 = erased
-- Once.LinCore.VCode.Emit.Straight.Straight
d_Straight_218 a0 a1 = ()
data T_Straight_218 = C_constructor_238
-- Once.LinCore.VCode.Emit.Straight.Straight.s-exec
d_s'45'exec_234 ::
  T_Straight_218 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_s'45'exec_234 = erased
-- Once.LinCore.VCode.Emit.Straight.Straight.s-ctrl
d_s'45'ctrl_236 ::
  T_Straight_218 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_s'45'ctrl_236 = erased
-- Once.LinCore.VCode.Emit.Straight.runS
d_runS_240 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_runS_240 v0 v1 v2
  = case coe v1 of
      [] -> coe v2
      (:) v3 v4
        -> coe
             MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1072
                (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v2)))
             (coe v2)
             (coe
                d_runS_240 (coe v0) (coe v4)
                (coe
                   MAlonzo.Code.Once.CCC.Machine.Flat.d_flat'45'step'45'straight_1270
                   (coe v0) (coe v3) (coe v2)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Straight.pc-step
d_pc'45'step_254 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_pc'45'step_254 = erased
-- Once.LinCore.VCode.Emit.Straight._.go
d_go_268 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_268 = erased
-- Once.LinCore.VCode.Emit.Straight.ctrls-end
d_ctrls'45'end_292 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ctrls'45'end_292 = erased
-- Once.LinCore.VCode.Emit.Straight.run-straight
d_run'45'straight_306 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_run'45'straight_306 v0 v1 v2 v3 ~v4 v5
  = du_run'45'straight_306 v0 v1 v2 v3 v5
du_run'45'straight_306 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_run'45'straight_306 v0 v1 v2 v3 v4
  = case coe v2 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.C_'91''93'_492)
                erased)
      (:) v5 v6
        -> case coe v4 of
             MAlonzo.Code.Data.List.Relation.Unary.All.C__'8759'__60 v9 v10
               -> coe
                    du_go_342 (coe v0) (coe v1) (coe v5) (coe v6) (coe v3) erased
                    (coe v10)
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1072
                       (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v3)))
                    erased
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Straight._.fs₁
d_fs'8321'_334 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_Straight_218 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_fs'8321'_334 v0 ~v1 v2 ~v3 v4 ~v5 ~v6 ~v7
  = du_fs'8321'_334 v0 v2 v4
du_fs'8321'_334 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_fs'8321'_334 v0 v1 v2
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_flat'45'step'45'straight_1270
      (coe v0) (coe v1) (coe v2)
-- Once.LinCore.VCode.Emit.Straight._.go
d_go_342 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_Straight_218 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_go_342 v0 v1 v2 v3 v4 v5 ~v6 v7 v8 v9
  = du_go_342 v0 v1 v2 v3 v4 v5 v7 v8 v9
du_go_342 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_go_342 v0 v1 v2 v3 v4 v5 v6 v7 v8
  = if coe v7
      then coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe (0 :: Integer))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.C_'91''93'_492)
                erased)
      else coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                addInt (coe (1 :: Integer))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      du_run'45'straight_306 (coe v0) (coe v1) (coe v3)
                      (coe du_fs'8321'_334 (coe v0) (coe v2) (coe v4)) (coe v6))))
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe
                   MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.C__'8759'__502 v2
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v8)
                      (coe v5 v8 (0 :: Integer) v2 erased))
                   (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                         (coe
                            du_run'45'straight_306 (coe v0) (coe v1) (coe v3)
                            (coe du_fs'8321'_334 (coe v0) (coe v2) (coe v4)) (coe v6)))))
                erased)
-- Once.LinCore.VCode.Emit.Straight._._.refl′
d_refl'8242'_354 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_Straight_218 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_refl'8242'_354 = erased
-- Once.LinCore.VCode.Emit.Straight._._._.sub0
d_sub0_366 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_Straight_218 ->
  MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sub0_366 = erased
-- Once.LinCore.VCode.Emit.Straight.runS-halted
d_runS'45'halted_404 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_runS'45'halted_404 = erased
-- Once.LinCore.VCode.Emit.Straight.runS-++
d_runS'45''43''43'_426 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_runS'45''43''43'_426 = erased
-- Once.LinCore.VCode.Emit.Straight._.fs₁
d_fs'8321'_444 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_fs'8321'_444 v0 v1 ~v2 ~v3 v4 = du_fs'8321'_444 v0 v1 v4
du_fs'8321'_444 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_fs'8321'_444 v0 v1 v2
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_flat'45'step'45'straight_1270
      (coe v0) (coe v1) (coe v2)
-- Once.LinCore.VCode.Emit.Straight._.go
d_go_448 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_448 = erased
-- Once.LinCore.VCode.Emit.Straight.st-load
d_st'45'load_462 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3680 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  T_Straight_218
d_st'45'load_462 = erased
-- Once.LinCore.VCode.Emit.Straight.st-store
d_st'45'store_476 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3672 -> T_Straight_218
d_st'45'store_476 = erased
-- Once.LinCore.VCode.Emit.Straight.st-alloc
d_st'45'alloc_490 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer -> T_Straight_218
d_st'45'alloc_490 = erased
-- Once.LinCore.VCode.Emit.Straight.st-free
d_st'45'free_500 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> T_Straight_218
d_st'45'free_500 = erased
-- Once.LinCore.VCode.Emit.Straight.st-free-chain
d_st'45'free'45'chain_514 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  T_Straight_218
d_st'45'free'45'chain_514 = erased
-- Once.LinCore.VCode.Emit.Straight.st-sigop
d_st'45'sigop_528 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> T_Straight_218
d_st'45'sigop_528 = erased
-- Once.LinCore.VCode.Emit.Straight.st-out-z
d_st'45'out'45'z_536 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Straight_218
d_st'45'out'45'z_536 = erased
