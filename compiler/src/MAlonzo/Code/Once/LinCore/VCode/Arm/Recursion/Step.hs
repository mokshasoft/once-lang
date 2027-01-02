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

module MAlonzo.Code.Once.LinCore.VCode.Arm.Recursion.Step where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Function.Base
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.LinCore.Events.FreeMonoid
import qualified MAlonzo.Code.Once.LinCore.Events.Semantics
import qualified MAlonzo.Code.Once.LinCore.Events.Spends
import qualified MAlonzo.Code.Once.LinCore.Image.Configurations
import qualified MAlonzo.Code.Once.LinCore.Image.Holds
import qualified MAlonzo.Code.Once.LinCore.Image.HoldsImage
import qualified MAlonzo.Code.Once.LinCore.Image.Machine
import qualified MAlonzo.Code.Once.LinCore.Image.Run
import qualified MAlonzo.Code.Once.LinCore.Image.Simulation
import qualified MAlonzo.Code.Once.LinCore.Image.SimulationLoop
import qualified MAlonzo.Code.Once.LinCore.Image.SimulationRun
import qualified MAlonzo.Code.Once.LinCore.Image.Universe
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Step
import qualified MAlonzo.Code.Once.LinCore.VCode.Sim.AheadRun
import qualified MAlonzo.Code.Once.LinCore.VCode.Sim.Relation
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.LinCore.VCode.Arm.Recursion.Step._.Defs
d_Defs_20 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Recursion.Step._.Hold
d_Hold_22 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.VCode.Arm.Recursion.Step._.LF∙
d_LF'8729'_24 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_LF'8729'_24 ~v0 ~v1 ~v2 = du_LF'8729'_24
du_LF'8729'_24 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_LF'8729'_24
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_LF'8729'_200
-- Once.LinCore.VCode.Arm.Recursion.Step._.LTm
d_LTm_26 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> ()
d_LTm_26 = erased
-- Once.LinCore.VCode.Arm.Recursion.Step._.LTy
d_LTy_28 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Recursion.Step._.Tm
d_Tm_32 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.VCode.Arm.Recursion.Step._.algE
d_algE_34 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Hold_776 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_algE_34 ~v0 ~v1 ~v2 = du_algE_34
du_algE_34 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Hold_776 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
du_algE_34 v0 v1 v2 v3 v4
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_algE_794 v0 v1 v4
-- Once.LinCore.VCode.Arm.Recursion.Step._.algF
d_algF_36 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Hold_776 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_algF_36 ~v0 ~v1 ~v2 = du_algF_36
du_algF_36 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Hold_776 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_algF_36 v0 v1 v2 v3 v4
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.du_algF_810 v0 v4
-- Once.LinCore.VCode.Arm.Recursion.Step._.Codeᴵ
d_Code'7477'_174 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.VCode.Arm.Recursion.Step._.compᴵ
d_comp'7477'_210 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268
d_comp'7477'_210 v0 ~v1 v2 = du_comp'7477'_210 v0 v2
du_comp'7477'_210 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268
du_comp'7477'_210 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Image.Machine.d_comp'7477'_1848 (coe v0)
      (coe v1)
-- Once.LinCore.VCode.Arm.Recursion.Step._.Ret
d_Ret_526 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.VCode.Arm.Recursion.Step._.StepI
d_StepI_528 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
            a16
  = ()
-- Once.LinCore.VCode.Arm.Recursion.Step._.StepsI
d_StepsI_600 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
             a16
  = ()
-- Once.LinCore.VCode.Arm.Recursion.Step._.loops
d_loops_602 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Image.Simulation.T_StepsI_2570 -> Integer
d_loops_602 ~v0 ~v1 ~v2 = du_loops_602
du_loops_602 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Image.Simulation.T_StepsI_2570 -> Integer
du_loops_602 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = coe
      MAlonzo.Code.Once.LinCore.Image.Simulation.du_loops_2782 v1 v5 v14
-- Once.LinCore.VCode.Arm.Recursion.Step._.Cfg
d_Cfg_642 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Recursion.Step._.Slots
d_Slots_646 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Recursion.Step._.Stk
d_Stk_648 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Recursion.Step._.see
d_see_650 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
d_see_650 ~v0 ~v1 ~v2 = du_see_650
du_see_650 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
du_see_650 v0 v1 v2
  = coe MAlonzo.Code.Once.LinCore.Image.Configurations.du_see_1000 v2
-- Once.LinCore.VCode.Arm.Recursion.Step._.Cfg.envs
d_envs_654 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978
d_envs_654 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Configurations.d_envs_1040 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step._.Cfg.opds
d_opds_656 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968
d_opds_656 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Configurations.d_opds_1042 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step._.In.CIn
d_CIn_904 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3098 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 -> ()
d_CIn_904 = erased
-- Once.LinCore.VCode.Arm.Recursion.Step._.MV
d_MV_1152 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Recursion.Step._.Trace
d_Trace_1154 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  ()
d_Trace_1154 = erased
-- Once.LinCore.VCode.Arm.Recursion.Step._.Run
d_Run_1180 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 = ()
-- Once.LinCore.VCode.Arm.Recursion.Step._.cnt
d_cnt_1182 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
d_cnt_1182 ~v0 ~v1 ~v2 = du_cnt_1182
du_cnt_1182 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
du_cnt_1182
  = coe MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6524
-- Once.LinCore.VCode.Arm.Recursion.Step._.ios
d_ios_1186 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  [MAlonzo.Code.Once.LinCore.Events.Semantics.T_Io_3408]
d_ios_1186 ~v0 ~v1 ~v2 = du_ios_1186
du_ios_1186 ::
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  [MAlonzo.Code.Once.LinCore.Events.Semantics.T_Io_3408]
du_ios_1186
  = coe MAlonzo.Code.Once.LinCore.Events.Semantics.du_ios_3430
-- Once.LinCore.VCode.Arm.Recursion.Step._.rounds
d_rounds_1226 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 -> Integer
d_rounds_1226 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = coe
      MAlonzo.Code.Once.LinCore.Events.Spends.du_rounds_652 (coe v0)
      (coe v1) (coe v2) v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
-- Once.LinCore.VCode.Arm.Recursion.Step._.Plain
d_Plain_1230 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Outcome_1214 ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 -> ()
d_Plain_1230 = erased
-- Once.LinCore.VCode.Arm.Recursion.Step._.InvH
d_InvH_1240 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = ()
-- Once.LinCore.VCode.Arm.Recursion.Step._.InvH.i-above
d_i'45'above_1248 ::
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_i'45'above_1248 = erased
-- Once.LinCore.VCode.Arm.Recursion.Step._.InvH.i-exact
d_i'45'exact_1250 ::
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_i'45'exact_1250 = erased
-- Once.LinCore.VCode.Arm.Recursion.Step._.InvH.i-le1
d_i'45'le1_1252 ::
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_i'45'le1_1252 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.HoldsImage.d_i'45'le1_2736 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step._.InvH.i-sees
d_i'45'sees_1254 ::
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 -> AgdaAny
d_i'45'sees_1254 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.HoldsImage.d_i'45'sees_2748
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step._.InvH.i-seesR
d_i'45'seesR_1256 ::
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 -> AgdaAny
d_i'45'seesR_1256 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.HoldsImage.d_i'45'seesR_2750
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step._.InvH.i-ser
d_i'45'ser_1258 ::
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_i'45'ser_1258 = erased
-- Once.LinCore.VCode.Arm.Recursion.Step._.VFun
d_VFun_1262 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Recursion.Step._.Machine.VState
d_VState_1274 a0 a1 a2 a3 a4 a5 a6 a7 = ()
-- Once.LinCore.VCode.Arm.Recursion.Step._.Machine.stepsS
d_stepsS_1298 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088
d_stepsS_1298 ~v0 ~v1 ~v2 = du_stepsS_1298
du_stepsS_1298 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088
du_stepsS_1298 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.du_stepsS_1304 v0 v2 v3 v4
      v5 v6 v7
-- Once.LinCore.VCode.Arm.Recursion.Step._.Machine.VState.blocks
d_blocks_1320 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_1320 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_1104 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step._.Machine.VState.code
d_code_1322 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_code_1322 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_code_1106 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step._.Machine.VState.env
d_env_1324 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_env_1324 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_env_1108 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step._.Machine.VState.frame
d_frame_1326 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 -> Integer
d_frame_1326 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_1102 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step._.Machine.VState.stack
d_stack_1328 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1064]
d_stack_1328 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_stack_1112 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step._.Machine.VState.vmem
d_vmem_1330 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358
d_vmem_1330 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_vmem_1110 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step._.VFun.arms
d_arms_1430 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
d_arms_1430 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_arms_258 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step._.VFun.blocks
d_blocks_1432 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_1432 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step._.VFun.entry
d_entry_1434 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_1434 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step._.VFun.frame
d_frame_1436 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_1436 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_248 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step._.VFun.name
d_name_1438 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_1438 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step._.VFun.params
d_params_1440 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_1440 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step._.VFun.retw
d_retw_1442 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_1442 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_256 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step._.Inj
d_Inj_1446 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) -> ()
d_Inj_1446 = erased
-- Once.LinCore.VCode.Arm.Recursion.Step._.clen
d_clen_1454 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  Integer
d_clen_1454 ~v0 ~v1 ~v2 = du_clen_1454
du_clen_1454 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  Integer
du_clen_1454 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Step.du_clen_3272 v2
-- Once.LinCore.VCode.Arm.Recursion.Step.held-drop
d_held'45'drop_1498 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  Integer ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_held'45'drop_1498 ~v0 ~v1 ~v2 v3 v4 ~v5 ~v6 v7 v8 ~v9 v10 ~v11
                    v12 v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 v21
  = du_held'45'drop_1498 v3 v4 v7 v8 v10 v12 v13 v21
du_held'45'drop_1498 ::
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_held'45'drop_1498 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Data.Nat.Properties.d_'43''45'mono'737''45''8804'_3682
      (coe
         MAlonzo.Code.Once.LinCore.Image.HoldsImage.du_OwnR_2446 (coe v6)
         (coe v7))
      (coe
         MAlonzo.Code.Function.Base.du__'45''10216'_'8739'_292
         (addInt
            (coe
               MAlonzo.Code.Once.LinCore.Image.Holds.du_own_66 (coe v0) (coe v2)
               (coe v7)))
         (\ v8 v9 -> v8)
         (coe
            MAlonzo.Code.Once.LinCore.Image.Holds.du_held_86 (coe v1) (coe v5)
            (coe v7))
         (addInt
            (coe
               MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6524 (coe v3)
               (coe v4) (coe v7))
            (coe
               MAlonzo.Code.Once.LinCore.Image.Holds.du_held_86 (coe v1) (coe v5)
               (coe v7))))
      (coe
         MAlonzo.Code.Function.Base.du_'8739'_'10217''45'__298
         (\ v8 v9 -> v9)
         (addInt
            (coe
               MAlonzo.Code.Once.LinCore.Image.Holds.du_own_66 (coe v0) (coe v2)
               (coe v7)))
         (coe
            MAlonzo.Code.Once.LinCore.Image.Holds.du_held_86 (coe v1) (coe v5)
            (coe v7))
         (addInt
            (coe
               MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6524 (coe v3)
               (coe v4) (coe v7))
            (coe
               MAlonzo.Code.Once.LinCore.Image.Holds.du_held_86 (coe v1) (coe v5)
               (coe v7))))
      (coe
         MAlonzo.Code.Data.Nat.Properties.d_'43''45'mono'691''45''8804'_3684
         (coe
            MAlonzo.Code.Once.LinCore.Image.Holds.du_own_66 (coe v0) (coe v2)
            (coe v7))
         (coe
            MAlonzo.Code.Once.LinCore.Image.Holds.du_held_86 (coe v1) (coe v5)
            (coe v7))
         (addInt
            (coe
               MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6524 (coe v3)
               (coe v4) (coe v7))
            (coe
               MAlonzo.Code.Once.LinCore.Image.Holds.du_held_86 (coe v1) (coe v5)
               (coe v7)))
         (coe
            MAlonzo.Code.Data.Nat.Properties.du_m'8804'n'43'm_3636
            (coe
               MAlonzo.Code.Once.LinCore.Image.Holds.du_held_86 (coe v1) (coe v5)
               (coe v7))))
-- Once.LinCore.VCode.Arm.Recursion.Step.RecOutW
d_RecOutW_1554 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
               a15
  = ()
data T_RecOutW_1554
  = C_rout_1610 MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
                Integer [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078]
                MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074 AgdaAny
-- Once.LinCore.VCode.Arm.Recursion.Step.RecOutW.w
d_w_1596 ::
  T_RecOutW_1554 -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
d_w_1596 v0
  = case coe v0 of
      C_rout_1610 v1 v2 v3 v4 v6 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.Step.RecOutW.n′
d_n'8242'_1598 :: T_RecOutW_1554 -> Integer
d_n'8242'_1598 v0
  = case coe v0 of
      C_rout_1610 v1 v2 v3 v4 v6 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.Step.RecOutW.t
d_t_1600 ::
  T_RecOutW_1554 -> [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078]
d_t_1600 v0
  = case coe v0 of
      C_rout_1610 v1 v2 v3 v4 v6 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.Step.RecOutW.run
d_run_1602 ::
  T_RecOutW_1554 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074
d_run_1602 v0
  = case coe v0 of
      C_rout_1610 v1 v2 v3 v4 v6 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.Step.RecOutW.nio
d_nio_1604 ::
  T_RecOutW_1554 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nio_1604 = erased
-- Once.LinCore.VCode.Arm.Recursion.Step.RecOutW.pl
d_pl_1606 :: T_RecOutW_1554 -> AgdaAny
d_pl_1606 v0
  = case coe v0 of
      C_rout_1610 v1 v2 v3 v4 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.Step.RecOutW.r0
d_r0_1608 ::
  T_RecOutW_1554 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r0_1608 = erased
-- Once.LinCore.VCode.Arm.Recursion.Step.RecOut
d_RecOut_1632 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> Integer -> ()
d_RecOut_1632 = erased
-- Once.LinCore.VCode.Arm.Recursion.Step.RecOut.nio
d_nio_1648 ::
  T_RecOutW_1554 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nio_1648 = erased
-- Once.LinCore.VCode.Arm.Recursion.Step.RecOut.n′
d_n'8242'_1650 :: T_RecOutW_1554 -> Integer
d_n'8242'_1650 v0 = coe d_n'8242'_1598 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step.RecOut.pl
d_pl_1652 :: T_RecOutW_1554 -> AgdaAny
d_pl_1652 v0 = coe d_pl_1606 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step.RecOut.r0
d_r0_1654 ::
  T_RecOutW_1554 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r0_1654 = erased
-- Once.LinCore.VCode.Arm.Recursion.Step.RecOut.run
d_run_1656 ::
  T_RecOutW_1554 ->
  MAlonzo.Code.Once.LinCore.Events.Semantics.T_Run_2074
d_run_1656 v0 = coe d_run_1602 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step.RecOut.t
d_t_1658 ::
  T_RecOutW_1554 -> [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078]
d_t_1658 v0 = coe d_t_1600 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step.RecOut.w
d_w_1660 ::
  T_RecOutW_1554 -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
d_w_1660 v0 = coe d_w_1596 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step.RS._.CIn
d_CIn_1690 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 -> ()
d_CIn_1690 = erased
-- Once.LinCore.VCode.Arm.Recursion.Step.RS._.FrameKeep
d_FrameKeep_1694 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 = ()
-- Once.LinCore.VCode.Arm.Recursion.Step.RS._.T₀
d_T'8320'_1698 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956
d_T'8320'_1698 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10
  = du_T'8320'_1698
du_T'8320'_1698 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956
du_T'8320'_1698
  = coe MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.du_T'8320'_6064
-- Once.LinCore.VCode.Arm.Recursion.Step.RS._.VRelated
d_VRelated_1700 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
                a15 a16 a17
  = ()
-- Once.LinCore.VCode.Arm.Recursion.Step.RS._.FrameKeep.k-frame
d_k'45'frame_1708 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_FrameKeep_6598 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_k'45'frame_1708 = erased
-- Once.LinCore.VCode.Arm.Recursion.Step.RS._.FrameKeep.k-free
d_k'45'free_1710 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_FrameKeep_6598 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_k'45'free_1710 = erased
-- Once.LinCore.VCode.Arm.Recursion.Step.RS._.FrameKeep.k-next
d_k'45'next_1712 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_FrameKeep_6598 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_k'45'next_1712 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.d_k'45'next_6626
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step.RS._.FrameKeep.k-saved
d_k'45'saved_1714 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_FrameKeep_6598 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_k'45'saved_1714 = erased
-- Once.LinCore.VCode.Arm.Recursion.Step.RS._.FrameKeep.k-slots
d_k'45'slots_1716 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_FrameKeep_6598 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_k'45'slots_1716 = erased
-- Once.LinCore.VCode.Arm.Recursion.Step.RS._.FrameKeep.k-stack
d_k'45'stack_1718 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_FrameKeep_6598 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_k'45'stack_1718 = erased
-- Once.LinCore.VCode.Arm.Recursion.Step.RS._.VRelated.v-here
d_v'45'here_1722 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_6714 ->
  AgdaAny
d_v'45'here_1722 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.d_v'45'here_6744
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step.RS._.VRelated.v-kr
d_v'45'kr_1724 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_6714 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_KR_6352
d_v'45'kr_1724 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.d_v'45'kr_6746
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step.RS._.VRelated.v-pt
d_v'45'pt_1726 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_6714 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VPnt_5966
d_v'45'pt_1726 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.d_v'45'pt_6742
      (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step.RS._.VRelated.v-run
d_v'45'run_1728 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_6714 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_v'45'run_1728 = erased
-- Once.LinCore.VCode.Arm.Recursion.Step.RS._.VRelated.v-θ
d_v'45'θ_1730 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_6714 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
d_v'45'θ_1730 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.d_v'45'θ_6740 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step.RS._.VState
d_VState_1746 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 = ()
-- Once.LinCore.VCode.Arm.Recursion.Step.RS._.stepsS
d_stepsS_1750 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088
d_stepsS_1750 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 v7 v8 ~v9 ~v10
  = du_stepsS_1750 v3 v7 v8
du_stepsS_1750 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088
du_stepsS_1750 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.du_stepsS_1304 (coe v0)
      (coe MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796) (coe v1)
      (coe v2)
-- Once.LinCore.VCode.Arm.Recursion.Step.RS._.VState.blocks
d_blocks_1754 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_1754 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_1104 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step.RS._.VState.code
d_code_1756 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_code_1756 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_code_1106 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step.RS._.VState.env
d_env_1758 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_env_1758 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_env_1108 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step.RS._.VState.frame
d_frame_1760 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 -> Integer
d_frame_1760 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_1102 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step.RS._.VState.stack
d_stack_1762 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1064]
d_stack_1762 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_stack_1112 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step.RS._.VState.vmem
d_vmem_1764 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358
d_vmem_1764 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_vmem_1110 (coe v0)
-- Once.LinCore.VCode.Arm.Recursion.Step.RS._.Tr
d_Tr_1768 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 -> ()
d_Tr_1768 = erased
-- Once.LinCore.VCode.Arm.Recursion.Step.RS.RecStep
d_RecStep_1804 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
               a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27
  = ()
data T_RecStep_1804
  = C_constructor_1896 Integer
                       MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 Integer
                       [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078]
                       MAlonzo.Code.Once.LinCore.Image.Simulation.T_StepsI_2570
                       MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_6714
                       MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_FrameKeep_6598
                       (Integer ->
                        MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
                        MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny)
-- Once.LinCore.VCode.Arm.Recursion.Step.RS.RecStep.N
d_N_1868 :: T_RecStep_1804 -> Integer
d_N_1868 v0
  = case coe v0 of
      C_constructor_1896 v1 v2 v3 v4 v5 v9 v12 v13 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.Step.RS.RecStep.x
d_x_1870 ::
  T_RecStep_1804 -> MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
d_x_1870 v0
  = case coe v0 of
      C_constructor_1896 v1 v2 v3 v4 v5 v9 v12 v13 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.Step.RS.RecStep.n″
d_n'8243'_1872 :: T_RecStep_1804 -> Integer
d_n'8243'_1872 v0
  = case coe v0 of
      C_constructor_1896 v1 v2 v3 v4 v5 v9 v12 v13 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.Step.RS.RecStep.t₂
d_t'8322'_1874 ::
  T_RecStep_1804 -> [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078]
d_t'8322'_1874 v0
  = case coe v0 of
      C_constructor_1896 v1 v2 v3 v4 v5 v9 v12 v13 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.Step.RS.RecStep.rest
d_rest_1876 ::
  T_RecStep_1804 ->
  MAlonzo.Code.Once.LinCore.Image.Simulation.T_StepsI_2570
d_rest_1876 v0
  = case coe v0 of
      C_constructor_1896 v1 v2 v3 v4 v5 v9 v12 v13 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.Step.RS.RecStep.nio
d_nio_1878 ::
  T_RecStep_1804 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nio_1878 = erased
-- Once.LinCore.VCode.Arm.Recursion.Step.RS.RecStep.zl
d_zl_1880 ::
  T_RecStep_1804 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_zl_1880 = erased
-- Once.LinCore.VCode.Arm.Recursion.Step.RS.RecStep.iot
d_iot_1882 ::
  T_RecStep_1804 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_iot_1882 = erased
-- Once.LinCore.VCode.Arm.Recursion.Step.RS.RecStep.base
d_base_1884 ::
  T_RecStep_1804 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_6714
d_base_1884 v0
  = case coe v0 of
      C_constructor_1896 v1 v2 v3 v4 v5 v9 v12 v13 -> coe v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.Step.RS.RecStep.log
d_log_1886 ::
  T_RecStep_1804 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_log_1886 = erased
-- Once.LinCore.VCode.Arm.Recursion.Step.RS.RecStep.inj′
d_inj'8242'_1890 ::
  T_RecStep_1804 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_inj'8242'_1890 = erased
-- Once.LinCore.VCode.Arm.Recursion.Step.RS.RecStep.keep
d_keep_1892 ::
  T_RecStep_1804 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_FrameKeep_6598
d_keep_1892 v0
  = case coe v0 of
      C_constructor_1896 v1 v2 v3 v4 v5 v9 v12 v13 -> coe v12
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.Step.RS.RecStep.tr
d_tr_1894 ::
  T_RecStep_1804 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_tr_1894 v0
  = case coe v0 of
      C_constructor_1896 v1 v2 v3 v4 v5 v9 v12 v13 -> coe v13
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.Step.RS.θ-subst
d_θ'45'subst_1918 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_6714 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_θ'45'subst_1918 = erased
-- Once.LinCore.VCode.Arm.Recursion.Step.RS.rec-stepG
d_rec'45'stepG_1980 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  AgdaAny ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_StepI_2606 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Image.Simulation.T_StepsI_2570 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_RecStep_1804
d_rec'45'stepG_1980 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10
                    ~v11 ~v12 ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 ~v21 ~v22 ~v23
                    ~v24 ~v25 ~v26 ~v27 ~v28 ~v29 ~v30 ~v31 ~v32 ~v33 ~v34 ~v35 v36 v37
                    ~v38 v39 ~v40 ~v41 v42
  = du_rec'45'stepG_1980 v36 v37 v39 v42
du_rec'45'stepG_1980 ::
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Image.Simulation.T_StepsI_2570 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_RecStep_1804
du_rec'45'stepG_1980 v0 v1 v2 v3
  = let v4
          = coe
              MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Step.du_uncons_3420
              (coe v2) in
    coe
      (case coe v4 of
         MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Step.C_uc_3388 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
           -> let v17
                    = coe
                        MAlonzo.Code.Once.LinCore.VCode.Sim.AheadRun.du_ahead'45'step_1992
                        (coe v14) in
              coe
                (case coe v17 of
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v18 v19
                     -> case coe v19 of
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v20 v21
                            -> coe
                                 seq (coe v21)
                                 (case coe v3 of
                                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v22 v23
                                      -> case coe v23 of
                                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v24 v25
                                             -> case coe v25 of
                                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v26 v27
                                                    -> case coe v27 of
                                                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v28 v29
                                                           -> case coe v28 of
                                                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v30 v31
                                                                  -> case coe v29 of
                                                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v32 v33
                                                                         -> case coe v33 of
                                                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v34 v35
                                                                                -> coe
                                                                                     C_constructor_1896
                                                                                     v22 v0 v1 v12
                                                                                     v18 v30 v34 v35
                                                                              _ -> MAlonzo.RTE.mazUnreachableError
                                                                       _ -> MAlonzo.RTE.mazUnreachableError
                                                                _ -> MAlonzo.RTE.mazUnreachableError
                                                         _ -> MAlonzo.RTE.mazUnreachableError
                                                  _ -> MAlonzo.RTE.mazUnreachableError
                                           _ -> MAlonzo.RTE.mazUnreachableError
                                    _ -> MAlonzo.RTE.mazUnreachableError)
                          _ -> MAlonzo.RTE.mazUnreachableError
                   _ -> MAlonzo.RTE.mazUnreachableError)
         _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.LinCore.VCode.Arm.Recursion.Step.RS.rec-stepK
d_rec'45'stepK_2120 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_6714 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  AgdaAny ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_StepI_2606 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Image.Simulation.T_StepsI_2570 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_RecStep_1804
d_rec'45'stepK_2120 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10
                    ~v11 ~v12 ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 ~v21 ~v22 ~v23
                    ~v24 ~v25 ~v26 ~v27 ~v28 ~v29 ~v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36
                    ~v37 ~v38 ~v39 v40 v41 ~v42 ~v43 v44 ~v45 ~v46 v47
  = du_rec'45'stepK_2120 v40 v41 v44 v47
du_rec'45'stepK_2120 ::
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Image.Simulation.T_StepsI_2570 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_RecStep_1804
du_rec'45'stepK_2120 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
        -> case coe v5 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> case coe v7 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v8 v9
                      -> case coe v9 of
                           MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
                             -> case coe v10 of
                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v12 v13
                                    -> case coe v11 of
                                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v14 v15
                                           -> coe
                                                seq (coe v15)
                                                (coe
                                                   du_rec'45'stepG_1980 (coe v0) (coe v1) (coe v2)
                                                   (coe
                                                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                      (coe v4)
                                                      (coe
                                                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                         (coe v6)
                                                         (coe
                                                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                            (coe v8)
                                                            (coe
                                                               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                               (coe
                                                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                                  (coe v12) erased)
                                                               (coe v11))))))
                                         _ -> MAlonzo.RTE.mazUnreachableError
                                  _ -> MAlonzo.RTE.mazUnreachableError
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.Step.RS.rec-step
d_rec'45'step_2254 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Hold_776 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_6714 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  AgdaAny ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_StepI_2606 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_RecOutW_1554 ->
  (Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  T_RecStep_1804
d_rec'45'step_2254 v0 v1 v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11
                   v12 v13 v14 ~v15 ~v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27
                   v28 v29 ~v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 ~v37 ~v38 ~v39 ~v40 ~v41
                   ~v42 ~v43 ~v44 ~v45 v46 v47
  = du_rec'45'step_2254
      v0 v1 v2 v11 v12 v13 v14 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26
      v27 v28 v29 v46 v47
du_rec'45'step_2254 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Hold_776 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  T_RecOutW_1554 ->
  (Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  T_RecStep_1804
du_rec'45'step_2254 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
                    v14 v15 v16 v17 v18 v19 v20 v21
  = case coe v12 of
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_owns_782
        -> coe
             du_rec'45'stepK_2120 (coe d_w_1596 (coe v20))
             (coe d_n'8242'_1598 (coe v20))
             (coe
                MAlonzo.Code.Once.LinCore.Image.Simulation.d_steps_3234
                (coe
                   du_P_2286 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v13)
                   (coe v14) (coe v15) (coe v16) (coe v17) (coe v18) (coe v19)
                   (coe v20)))
             (coe v21 (d_n'8242'_1598 (coe v20)))
      MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784
        -> coe
             du_rec'45'stepK_2120 (coe d_w_1596 (coe v20))
             (coe d_n'8242'_1598 (coe v20))
             (coe
                MAlonzo.Code.Once.LinCore.Image.Simulation.d_steps_3234
                (coe
                   du_P_2320 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
                   (coe v6) (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v13)
                   (coe v14) (coe v15) (coe v16) (coe v17) (coe v18) (coe v19)
                   (coe v20)))
             (coe v21 (d_n'8242'_1598 (coe v20)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Recursion.Step.RS._.P
d_P_2286 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_6714 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_StepI_2606 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_RecOutW_1554 ->
  (Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  MAlonzo.Code.Once.LinCore.Image.Simulation.T_OutI_3186
d_P_2286 v0 v1 v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11 v12 v13 v14
         v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 ~v27 ~v28 ~v29 ~v30
         ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 ~v37 ~v38 ~v39 ~v40 ~v41 ~v42 v43
         ~v44
  = du_P_2286
      v0 v1 v2 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24
      v25 v26 v43
du_P_2286 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  T_RecOutW_1554 ->
  MAlonzo.Code.Once.LinCore.Image.Simulation.T_OutI_3186
du_P_2286 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
          v17 v18 v19
  = coe
      MAlonzo.Code.Once.LinCore.Image.SimulationRun.d_simI_1298 (coe v0)
      (coe v1) (coe v2) (coe v3) (coe v4) (coe v6)
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v5))
      (coe v10)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v5 v6 v11
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_owns_782) v12)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Configurations.du_see_1000
         (coe v15))
      (coe v16)
      (coe
         MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
         (coe d_w_1596 (coe v19)) (coe d_n'8242'_1598 (coe v19)))
      (coe v18) (coe d_t_1600 (coe v19)) (coe d_run_1602 (coe v19))
      (coe d_pl_1606 (coe v19))
      (coe
         MAlonzo.Code.Once.LinCore.Image.SimulationLoop.C_ctx_474 v7 v8
         (coe MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.du_T'8320'_6064)
         v9 v15 v17 v13 v14)
-- Once.LinCore.VCode.Arm.Recursion.Step.RS._.P
d_P_2320 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_6714 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_StepI_2606 ->
  (MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_RecOutW_1554 ->
  (Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  MAlonzo.Code.Once.LinCore.Image.Simulation.T_OutI_3186
d_P_2320 v0 v1 v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11 v12 v13 v14
         v15 v16 v17 v18 v19 ~v20 v21 v22 v23 v24 v25 v26 v27 ~v28 ~v29 ~v30
         ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 ~v37 ~v38 ~v39 ~v40 ~v41 ~v42 ~v43
         v44 ~v45
  = du_P_2320
      v0 v1 v2 v11 v12 v13 v14 v15 v16 v17 v18 v19 v21 v22 v23 v24 v25
      v26 v27 v44
du_P_2320 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  T_RecOutW_1554 ->
  MAlonzo.Code.Once.LinCore.Image.Simulation.T_OutI_3186
du_P_2320 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16
          v17 v18 v19
  = coe
      MAlonzo.Code.Once.LinCore.Image.SimulationRun.d_simI_1298 (coe v0)
      (coe v1) (coe v2) (coe v3) (coe v4)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C__'8855't__186
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_μt_196 (coe v5))
         (coe v6))
      (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_One_182) (coe v10)
      (coe
         MAlonzo.Code.Once.LinCore.Core.Syntax.C_lcata_1002 v5 v6 v11
         (coe MAlonzo.Code.Once.LinCore.Core.Syntax.C_borrows_784) v12)
      (coe
         MAlonzo.Code.Once.LinCore.Image.Configurations.du_see_1000
         (coe v15))
      (coe v16)
      (coe
         MAlonzo.Code.Once.LinCore.Events.Semantics.C_gives_1218
         (coe d_w_1596 (coe v19)) (coe d_n'8242'_1598 (coe v19)))
      (coe v18) (coe d_t_1600 (coe v19)) (coe d_run_1602 (coe v19))
      (coe d_pl_1606 (coe v19))
      (coe
         MAlonzo.Code.Once.LinCore.Image.SimulationLoop.C_ctx_474 v7 v8
         (coe MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.du_T'8320'_6064)
         v9 v15 v17 v13 v14)
-- Once.LinCore.VCode.Arm.Recursion.Step._.Ctx
d_Ctx_2535 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Arm.Recursion.Step._.Sh
d_Sh_2603 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Recursion.Step._.Outcome
d_Outcome_5569 a0 a1 a2 a3 = ()
