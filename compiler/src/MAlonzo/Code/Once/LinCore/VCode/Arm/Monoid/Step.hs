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

module MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Step where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Empty
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Function.Base
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.Core.Syntax
import qualified MAlonzo.Code.Once.LinCore.Core.Values
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.NormaliseSound
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid
import qualified MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion
import qualified MAlonzo.Code.Once.LinCore.Events.Semantics
import qualified MAlonzo.Code.Once.LinCore.Image.Configurations
import qualified MAlonzo.Code.Once.LinCore.Image.Holds
import qualified MAlonzo.Code.Once.LinCore.Image.HoldsImage
import qualified MAlonzo.Code.Once.LinCore.Image.Machine
import qualified MAlonzo.Code.Once.LinCore.Image.Run
import qualified MAlonzo.Code.Once.LinCore.Image.Simulation
import qualified MAlonzo.Code.Once.LinCore.Image.SimulationLoop
import qualified MAlonzo.Code.Once.LinCore.Image.Universe
import qualified MAlonzo.Code.Once.LinCore.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImagePath
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun
import qualified MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop
import qualified MAlonzo.Code.Once.LinCore.VCode.Compile.Lower
import qualified MAlonzo.Code.Once.LinCore.VCode.Sim.AheadRun
import qualified MAlonzo.Code.Once.LinCore.VCode.Sim.Relation
import qualified MAlonzo.Code.Once.LinCore.VCode.Sim.Step.FoldCall
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.SourcePath
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.LinCore.VCode.Arm.Monoid.Step._.LTy
d_LTy_11 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Monoid.Step._.Defs
d_Defs_22 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Monoid.Step._.LF∙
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
-- Once.LinCore.VCode.Arm.Monoid.Step._.LTm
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
-- Once.LinCore.VCode.Arm.Monoid.Step._.Sig
d_Sig_30 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Monoid.Step._.Tm
d_Tm_34 a0 a1 a2 a3 a4 a5 a6 = ()
-- Once.LinCore.VCode.Arm.Monoid.Step._.Sig.info
d_info_46 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102
d_info_46 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_info_694 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step._.Sig.sA
d_sA_48 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sA_48 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sA_690 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step._.Sig.sB
d_sB_50 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8
d_sB_50 v0
  = coe MAlonzo.Code.Once.LinCore.Core.Syntax.d_sB_692 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step._.monoidFold?
d_monoidFold'63'_140 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842
d_monoidFold'63'_140 v0 ~v1 ~v2 = du_monoidFold'63'_140 v0
du_monoidFold'63'_140 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  Maybe
    MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842
du_monoidFold'63'_140 v0
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.d_monoidFold'63'_1180
      (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step._.LIST
d_LIST_144 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_LIST_144 ~v0 ~v1 ~v2 = du_LIST_144
du_LIST_144 ::
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_LIST_144
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
-- Once.LinCore.VCode.Arm.Monoid.Step._.NAT
d_NAT_150 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
d_NAT_150 ~v0 ~v1 ~v2 = du_NAT_150
du_NAT_150 :: MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136
du_NAT_150
  = coe
      MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_NAT_1098
-- Once.LinCore.VCode.Arm.Monoid.Step._.BSig
d_BSig_182 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Monoid.Step._.Codeᴵ
d_Code'7477'_188 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.VCode.Arm.Monoid.Step._.Insᴵ
d_Ins'7477'_190 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.VCode.Arm.Monoid.Step._.Key
d_Key_194 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Monoid.Step._.BSig.cod
d_cod_396 ::
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_cod_396 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Machine.d_cod_1040 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step._.BSig.dom
d_dom_398 ::
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_dom_398 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Machine.d_dom_1038 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step._.BSig.top
d_top_400 ::
  MAlonzo.Code.Once.LinCore.Image.Machine.T_BSig_1028 ->
  Maybe MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180
d_top_400 v0
  = coe MAlonzo.Code.Once.LinCore.Image.Machine.d_top_1036 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step._.MonoidFold
d_MonoidFold_421 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Monoid.Step._.Ret
d_Ret_540 a0 a1 a2 a3 a4 = ()
-- Once.LinCore.VCode.Arm.Monoid.Step._.StepI
d_StepI_542 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
            a16
  = ()
-- Once.LinCore.VCode.Arm.Monoid.Step._.StepsI
d_StepsI_616 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
             a16
  = ()
-- Once.LinCore.VCode.Arm.Monoid.Step._.isLoop
d_isLoop_620 ::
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
  MAlonzo.Code.Once.LinCore.Image.Run.T_StepI_2606 -> Integer
d_isLoop_620 ~v0 ~v1 ~v2 = du_isLoop_620
du_isLoop_620 ::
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
  MAlonzo.Code.Once.LinCore.Image.Run.T_StepI_2606 -> Integer
du_isLoop_620 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = coe
      MAlonzo.Code.Once.LinCore.Image.Simulation.du_isLoop_2750 v1 v5
-- Once.LinCore.VCode.Arm.Monoid.Step._.loops
d_loops_622 ::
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
d_loops_622 ~v0 ~v1 ~v2 = du_loops_622
du_loops_622 ::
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
du_loops_622 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14
  = coe
      MAlonzo.Code.Once.LinCore.Image.Simulation.du_loops_2782 v1 v5 v14
-- Once.LinCore.VCode.Arm.Monoid.Step._.Cfg
d_Cfg_656 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Monoid.Step._.Sh
d_Sh_660 a0 a1 a2 = ()
-- Once.LinCore.VCode.Arm.Monoid.Step._.Slots
d_Slots_664 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Monoid.Step._.Stk
d_Stk_666 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Monoid.Step._.see
d_see_668 ::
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
d_see_668 ~v0 ~v1 ~v2 = du_see_668
du_see_668 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988
du_see_668 v0 v1 v2
  = coe MAlonzo.Code.Once.LinCore.Image.Configurations.du_see_1000 v2
-- Once.LinCore.VCode.Arm.Monoid.Step._.Cfg.envs
d_envs_672 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978
d_envs_672 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Configurations.d_envs_1040 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step._.Cfg.opds
d_opds_674 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968
d_opds_674 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Configurations.d_opds_1042 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step._.Sh.env
d_env_678 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_env_678 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Configurations.d_env_962 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step._.Sh.ops
d_ops_680 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180]
d_ops_680 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.Configurations.d_ops_964 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step._.allK
d_allK_718 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_allK_718 ~v0 ~v1 ~v2 = du_allK_718
du_allK_718 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
du_allK_718
  = coe MAlonzo.Code.Once.LinCore.Image.Universe.du_allK_3432
-- Once.LinCore.VCode.Arm.Monoid.Step._.univ
d_univ_858 ::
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
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110
d_univ_858 v0 ~v1 v2 = du_univ_858 v0 v2
du_univ_858 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110
du_univ_858 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.d_univ_3444 (coe v0)
      (coe v1)
-- Once.LinCore.VCode.Arm.Monoid.Step._.In.CIn
d_CIn_928 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 -> ()
d_CIn_928 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step._.ProgramW.ncty
d_ncty_1140 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
d_ncty_1140 v0 ~v1 v2 = du_ncty_1140 v0 v2
du_ncty_1140 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34
du_ncty_1140 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = coe
      MAlonzo.Code.Once.LinCore.Image.Universe.du_ncty_6956 (coe v0)
      (coe v1) v2 v3 v4 v5 v7 v8 v9
-- Once.LinCore.VCode.Arm.Monoid.Step._.Id
d_Id_1176 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  ()
d_Id_1176 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step._.MV
d_MV_1178 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Monoid.Step._.Trace
d_Trace_1180 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  ()
d_Trace_1180 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step._.Heap
d_Heap_1206 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  ()
d_Heap_1206 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step._.er
d_er_1210 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> AgdaAny
d_er_1210 v0 v1 ~v2 = du_er_1210 v0 v1
du_er_1210 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 -> AgdaAny
du_er_1210 v0 v1
  = coe
      MAlonzo.Code.Once.LinCore.Events.Semantics.du_er_1172 (coe v0)
      (coe v1)
-- Once.LinCore.VCode.Arm.Monoid.Step._.ios
d_ios_1212 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  [MAlonzo.Code.Once.LinCore.Events.Semantics.T_Io_3408]
d_ios_1212 ~v0 ~v1 ~v2 = du_ios_1212
du_ios_1212 ::
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  [MAlonzo.Code.Once.LinCore.Events.Semantics.T_Io_3408]
du_ios_1212
  = coe MAlonzo.Code.Once.LinCore.Events.Semantics.du_ios_3430
-- Once.LinCore.VCode.Arm.Monoid.Step._.InvH
d_InvH_1222 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = ()
-- Once.LinCore.VCode.Arm.Monoid.Step._.InvH.i-above
d_i'45'above_1230 ::
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_i'45'above_1230 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step._.InvH.i-exact
d_i'45'exact_1232 ::
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_i'45'exact_1232 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step._.InvH.i-le1
d_i'45'le1_1234 ::
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_i'45'le1_1234 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.HoldsImage.d_i'45'le1_2736 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step._.InvH.i-sees
d_i'45'sees_1236 ::
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 -> AgdaAny
d_i'45'sees_1236 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.HoldsImage.d_i'45'sees_2748
      (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step._.InvH.i-seesR
d_i'45'seesR_1238 ::
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 -> AgdaAny
d_i'45'seesR_1238 v0
  = coe
      MAlonzo.Code.Once.LinCore.Image.HoldsImage.d_i'45'seesR_2750
      (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step._.InvH.i-ser
d_i'45'ser_1240 ::
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_i'45'ser_1240 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step._.VFun
d_VFun_1244 a0 a1 a2 a3 = ()
-- Once.LinCore.VCode.Arm.Monoid.Step._.Machine.VState
d_VState_1256 a0 a1 a2 a3 a4 a5 a6 a7 = ()
-- Once.LinCore.VCode.Arm.Monoid.Step._.Machine.findFn
d_findFn_1270 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_findFn_1270 ~v0 ~v1 ~v2 = du_findFn_1270
du_findFn_1270 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22 ->
  Maybe MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_findFn_1270 v0 v1 v2 v3 v4 v5 v6
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.du_findFn_1040 v5 v6
-- Once.LinCore.VCode.Arm.Monoid.Step._.Machine.stepsS
d_stepsS_1280 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088
d_stepsS_1280 ~v0 ~v1 ~v2 = du_stepsS_1280
du_stepsS_1280 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088
du_stepsS_1280 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.du_stepsS_1304 v0 v2 v3 v4
      v5 v6 v7
-- Once.LinCore.VCode.Arm.Monoid.Step._.Machine.VState.blocks
d_blocks_1302 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_1302 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_1104 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step._.Machine.VState.code
d_code_1304 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_code_1304 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_code_1106 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step._.Machine.VState.env
d_env_1306 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_env_1306 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_env_1108 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step._.Machine.VState.frame
d_frame_1308 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 -> Integer
d_frame_1308 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_1102 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step._.Machine.VState.stack
d_stack_1310 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1064]
d_stack_1310 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_stack_1112 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step._.Machine.VState.vmem
d_vmem_1312 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358
d_vmem_1312 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_vmem_1110 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step._.VFun.arms
d_arms_1412 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [Integer]
d_arms_1412 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_arms_258 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step._.VFun.blocks
d_blocks_1414 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_1414 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_254 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step._.VFun.entry
d_entry_1416 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_entry_1416 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_entry_252 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step._.VFun.frame
d_frame_1418 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_frame_1418 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_248 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step._.VFun.name
d_name_1420 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 ->
  MAlonzo.Code.Once.CCC.Label.T_EntryId_22
d_name_1420 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_name_246 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step._.VFun.params
d_params_1422 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> [AgdaAny]
d_params_1422 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_params_250 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step._.VFun.retw
d_retw_1424 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer
d_retw_1424 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_retw_256 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step._.muLay
d_muLay_1430 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_MuLay_2606
d_muLay_1430 ~v0 ~v1 ~v2 = du_muLay_1430
du_muLay_1430 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.T_MuLay_2606
du_muLay_1430
  = coe MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_muLay_2614
-- Once.LinCore.VCode.Arm.Monoid.Step._.Lowering.monoidFoldFun
d_monoidFoldFun_1688 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
d_monoidFoldFun_1688 ~v0 ~v1 ~v2 = du_monoidFoldFun_1688
du_monoidFoldFun_1688 ::
  MAlonzo.Code.Once.LinCore.Image.Universe.T_Univ_3110 ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34) ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228
du_monoidFoldFun_1688 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Compile.Lower.du_monoidFoldFun_6968
      v2 v3 v4 v5
-- Once.LinCore.VCode.Arm.Monoid.Step._.Ctx
d_Ctx_2855 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Arm.Monoid.Step._.idx
d_idx_3114 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  () ->
  AgdaAny ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> Integer
d_idx_3114 ~v0 ~v1 ~v2 = du_idx_3114
du_idx_3114 ::
  () ->
  AgdaAny ->
  [AgdaAny] ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 -> Integer
du_idx_3114 v0 v1 v2 v3
  = coe MAlonzo.Code.Once.LinCore.Lower.du_idx_844 v2 v3
-- Once.LinCore.VCode.Arm.Monoid.Step._.nameOf
d_nameOf_3116 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  Integer -> MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
d_nameOf_3116 ~v0 ~v1 ~v2 = du_nameOf_3116
du_nameOf_3116 ::
  Integer -> MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
du_nameOf_3116 = coe MAlonzo.Code.Once.LinCore.Lower.du_nameOf_814
-- Once.LinCore.VCode.Arm.Monoid.Step._.wsz
d_wsz_3120 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
d_wsz_3120 ~v0 ~v1 ~v2 = du_wsz_3120
du_wsz_3120 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 -> Integer
du_wsz_3120 = coe MAlonzo.Code.Once.LinCore.Core.Values.du_wsz_826
-- Once.LinCore.VCode.Arm.Monoid.Step._.FoldR
d_FoldR_3128 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 = ()
-- Once.LinCore.VCode.Arm.Monoid.Step._.FoldPath
d_FoldPath_3156 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
                a15 a16 a17 a18
  = ()
-- Once.LinCore.VCode.Arm.Monoid.Step._.FoldPath.fo
d_fo_3166 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImagePath.T_FoldPath_974 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FOut_1298
d_fo_3166 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImagePath.d_fo_1014
      (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step._.FoldPath.nio
d_nio_3168 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImagePath.T_FoldPath_974 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nio_3168 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step._.FoldPath.path
d_path_3170 ::
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImagePath.T_FoldPath_974 ->
  MAlonzo.Code.Once.LinCore.Image.Simulation.T_OutI_3186
d_path_3170 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImagePath.d_path_1016
      (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step._.Inj
d_Inj_3174 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) -> ()
d_Inj_3174 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step.inj-less
d_inj'45'less_3188 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_inj'45'less_3188 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step.eta-int
d_eta'45'int_3208 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_eta'45'int_3208 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step.held-drop
d_held'45'drop_3242 ::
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
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  Integer ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_held'45'drop_3242 ~v0 ~v1 ~v2 v3 v4 ~v5 ~v6 v7 v8 v9 ~v10 v11 v12
                    ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 v19
  = du_held'45'drop_3242 v3 v4 v7 v8 v9 v11 v12 v19
du_held'45'drop_3242 ::
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_held'45'drop_3242 v0 v1 v2 v3 v4 v5 v6 v7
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
               MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576 (coe v3)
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
               MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576 (coe v3)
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
               MAlonzo.Code.Once.LinCore.Events.Semantics.du_cnt_6576 (coe v3)
               (coe v4) (coe v7))
            (coe
               MAlonzo.Code.Once.LinCore.Image.Holds.du_held_86 (coe v1) (coe v5)
               (coe v7)))
         (coe
            MAlonzo.Code.Data.Nat.Properties.du_m'8804'n'43'm_3636
            (coe
               MAlonzo.Code.Once.LinCore.Image.Holds.du_held_86 (coe v1) (coe v5)
               (coe v7))))
-- Once.LinCore.VCode.Arm.Monoid.Step.clen
d_clen_3272 ::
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
d_clen_3272 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_clen_3272 v5
du_clen_3272 ::
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  Integer
du_clen_3272 v0
  = let v1 = 0 :: Integer in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.LinCore.Image.Machine.C__'10814'__1702 v3 v5 v6
           -> coe addInt (coe (1 :: Integer)) (coe du_clen_3272 (coe v6))
         _ -> coe v1)
-- Once.LinCore.VCode.Arm.Monoid.Step.Uncons
d_Uncons_3308 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
              a16 a17
  = ()
data T_Uncons_3308
  = C_uc_3388 MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956
              MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956
              MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268
              MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168
              MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 Integer
              [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078]
              [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078]
              MAlonzo.Code.Once.LinCore.Image.Run.T_StepI_2606
              MAlonzo.Code.Once.LinCore.Image.Simulation.T_StepsI_2570
-- Once.LinCore.VCode.Arm.Monoid.Step.Uncons.sh₁
d_sh'8321'_3364 ::
  T_Uncons_3308 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956
d_sh'8321'_3364 v0
  = case coe v0 of
      C_uc_3388 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Monoid.Step.Uncons.U₁
d_U'8321'_3366 ::
  T_Uncons_3308 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956
d_U'8321'_3366 v0
  = case coe v0 of
      C_uc_3388 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Monoid.Step.Uncons.c₁
d_c'8321'_3368 ::
  T_Uncons_3308 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268
d_c'8321'_3368 v0
  = case coe v0 of
      C_uc_3388 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Monoid.Step.Uncons.r₁
d_r'8321'_3370 ::
  T_Uncons_3308 -> MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168
d_r'8321'_3370 v0
  = case coe v0 of
      C_uc_3388 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Monoid.Step.Uncons.m₁
d_m'8321'_3372 ::
  T_Uncons_3308 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032
d_m'8321'_3372 v0
  = case coe v0 of
      C_uc_3388 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Monoid.Step.Uncons.n₁
d_n'8321'_3374 :: T_Uncons_3308 -> Integer
d_n'8321'_3374 v0
  = case coe v0 of
      C_uc_3388 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Monoid.Step.Uncons.t₀
d_t'8320'_3376 ::
  T_Uncons_3308 -> [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078]
d_t'8320'_3376 v0
  = case coe v0 of
      C_uc_3388 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Monoid.Step.Uncons.t₂
d_t'8322'_3378 ::
  T_Uncons_3308 -> [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078]
d_t'8322'_3378 v0
  = case coe v0 of
      C_uc_3388 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Monoid.Step.Uncons.first
d_first_3380 ::
  T_Uncons_3308 -> MAlonzo.Code.Once.LinCore.Image.Run.T_StepI_2606
d_first_3380 v0
  = case coe v0 of
      C_uc_3388 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 -> coe v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Monoid.Step.Uncons.rest
d_rest_3382 ::
  T_Uncons_3308 ->
  MAlonzo.Code.Once.LinCore.Image.Simulation.T_StepsI_2570
d_rest_3382 v0
  = case coe v0 of
      C_uc_3388 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 -> coe v10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Monoid.Step.Uncons.tr
d_tr_3384 ::
  T_Uncons_3308 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_tr_3384 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step.Uncons.lps
d_lps_3386 ::
  T_Uncons_3308 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lps_3386 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step.uncons
d_uncons_3420 ::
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
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Image.Simulation.T_StepsI_2570 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 -> T_Uncons_3308
d_uncons_3420 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
              ~v12 ~v13 ~v14 ~v15 ~v16 v17 ~v18
  = du_uncons_3420 v17
du_uncons_3420 ::
  MAlonzo.Code.Once.LinCore.Image.Simulation.T_StepsI_2570 ->
  T_Uncons_3308
du_uncons_3420 v0
  = case coe v0 of
      MAlonzo.Code.Once.LinCore.Image.Simulation.C_done_2586
        -> coe MAlonzo.Code.Data.Empty.du_'8869''45'elim_12
      MAlonzo.Code.Once.LinCore.Image.Simulation.C__'10219'__2628 v3 v4 v9 v10 v14 v17 v19 v20 v21 v22
        -> coe C_uc_3388 v3 v4 v9 v10 v14 v17 v19 v20 v21 v22
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Monoid.Step.loops-tr
d_loops'45'tr_3466 ::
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
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.Image.Simulation.T_StepsI_2570 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_loops'45'tr_3466 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.CIn
d_CIn_3518 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 -> ()
d_CIn_3518 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.FrameKeep
d_FrameKeep_3522 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 = ()
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.T₀
d_T'8320'_3526 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956
d_T'8320'_3526 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
  = du_T'8320'_3526
du_T'8320'_3526 ::
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956
du_T'8320'_3526
  = coe MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.du_T'8320'_6014
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.VRelated
d_VRelated_3528 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
                a15 a16 a17 a18
  = ()
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.FrameKeep.k-frame
d_k'45'frame_3536 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_FrameKeep_6276 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_k'45'frame_3536 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.FrameKeep.k-free
d_k'45'free_3538 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_FrameKeep_6276 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_k'45'free_3538 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.FrameKeep.k-next
d_k'45'next_3540 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_FrameKeep_6276 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_k'45'next_3540 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.d_k'45'next_6304
      (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.FrameKeep.k-saved
d_k'45'saved_3542 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_FrameKeep_6276 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_k'45'saved_3542 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.FrameKeep.k-slots
d_k'45'slots_3544 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_FrameKeep_6276 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_k'45'slots_3544 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.FrameKeep.k-stack
d_k'45'stack_3546 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_FrameKeep_6276 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_k'45'stack_3546 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.VRelated.v-here
d_v'45'here_3550 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_6436 ->
  AgdaAny
d_v'45'here_3550 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.d_v'45'here_6466
      (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.VRelated.v-kr
d_v'45'kr_3552 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_6436 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_KR_6062
d_v'45'kr_3552 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.d_v'45'kr_6468
      (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.VRelated.v-pt
d_v'45'pt_3554 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_6436 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VPnt_5916
d_v'45'pt_3554 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.d_v'45'pt_6464
      (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.VRelated.v-run
d_v'45'run_3556 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_6436 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_v'45'run_3556 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.VRelated.v-θ
d_v'45'θ_3558 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_6436 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer
d_v'45'θ_3558 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.d_v'45'θ_6462 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.VState
d_VState_3574 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 = ()
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.stepsS
d_stepsS_3578 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088
d_stepsS_3578 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 v7 v8 ~v9 ~v10 ~v11
  = du_stepsS_3578 v3 v7 v8
du_stepsS_3578 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088
du_stepsS_3578 v0 v1 v2
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Syntax.du_stepsS_1304 (coe v0)
      (coe MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796) (coe v1)
      (coe v2)
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.VState.blocks
d_blocks_3582 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VBlock_212]
d_blocks_3582 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_blocks_1104 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.VState.code
d_code_3584 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VCode_188
d_code_3584 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_code_1106 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.VState.env
d_env_3586 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_env_3586 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_env_1108 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.VState.frame
d_frame_3588 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 -> Integer
d_frame_3588 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_frame_1102 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.VState.stack
d_stack_3590 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Susp_1064]
d_stack_3590 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_stack_1112 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.VState.vmem
d_vmem_3592 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358
d_vmem_3592 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_vmem_1110 (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.MonoidArch
d_MonoidArch_3596 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 = ()
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.MonoidArch.bits
d_bits_3606 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Step.FoldCall.T_MonoidArch_3750 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_bits_3606 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.MonoidArch.lit-int
d_lit'45'int_3612 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Step.FoldCall.T_MonoidArch_3750 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lit'45'int_3612 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.MonoidArch.lit-kept
d_lit'45'kept_3614 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Step.FoldCall.T_MonoidArch_3750 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.Loop.T_Kept_2944
d_lit'45'kept_3614 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.MonoidArch.lit-out
d_lit'45'out_3616 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Step.FoldCall.T_MonoidArch_3750 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  AgdaAny ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lit'45'out_3616 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.MonoidArch.litW
d_litW_3618 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Step.FoldCall.T_MonoidArch_3750 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  AgdaAny -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_litW_3618 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Step.FoldCall.d_litW_3816
      (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.MonoidArch.rx
d_rx_3620 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Step.FoldCall.T_MonoidArch_3750 ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Entry_10 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_358 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_rx_3620 v0
  = coe
      MAlonzo.Code.Once.LinCore.VCode.Sim.Step.FoldCall.d_rx_3812
      (coe v0)
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.MonoidArch.w-int
d_w'45'int_3622 ::
  MAlonzo.Code.Once.LinCore.VCode.Sim.Step.FoldCall.T_MonoidArch_3750 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_w'45'int_3622 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.Tr
d_Tr_3626 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 -> ()
d_Tr_3626 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step.ST.SumStep
d_SumStep_3660 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
               a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27
  = ()
data T_SumStep_3660
  = C_constructor_3750 Integer Integer Integer
                       [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078]
                       MAlonzo.Code.Once.LinCore.Image.Simulation.T_StepsI_2570
                       MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_6436
                       MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_FrameKeep_6276
                       (Integer ->
                        MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
                        MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny)
-- Once.LinCore.VCode.Arm.Monoid.Step.ST.SumStep.N
d_N_3722 :: T_SumStep_3660 -> Integer
d_N_3722 v0
  = case coe v0 of
      C_constructor_3750 v1 v2 v3 v4 v5 v9 v12 v13 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Monoid.Step.ST.SumStep.x
d_x_3724 :: T_SumStep_3660 -> Integer
d_x_3724 v0
  = case coe v0 of
      C_constructor_3750 v1 v2 v3 v4 v5 v9 v12 v13 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Monoid.Step.ST.SumStep.n″
d_n'8243'_3726 :: T_SumStep_3660 -> Integer
d_n'8243'_3726 v0
  = case coe v0 of
      C_constructor_3750 v1 v2 v3 v4 v5 v9 v12 v13 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Monoid.Step.ST.SumStep.t₂
d_t'8322'_3728 ::
  T_SumStep_3660 -> [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078]
d_t'8322'_3728 v0
  = case coe v0 of
      C_constructor_3750 v1 v2 v3 v4 v5 v9 v12 v13 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Monoid.Step.ST.SumStep.rest
d_rest_3730 ::
  T_SumStep_3660 ->
  MAlonzo.Code.Once.LinCore.Image.Simulation.T_StepsI_2570
d_rest_3730 v0
  = case coe v0 of
      C_constructor_3750 v1 v2 v3 v4 v5 v9 v12 v13 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Monoid.Step.ST.SumStep.nio
d_nio_3732 ::
  T_SumStep_3660 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nio_3732 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step.ST.SumStep.zl
d_zl_3734 ::
  T_SumStep_3660 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_zl_3734 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step.ST.SumStep.iot
d_iot_3736 ::
  T_SumStep_3660 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_iot_3736 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step.ST.SumStep.base
d_base_3738 ::
  T_SumStep_3660 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_6436
d_base_3738 v0
  = case coe v0 of
      C_constructor_3750 v1 v2 v3 v4 v5 v9 v12 v13 -> coe v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Monoid.Step.ST.SumStep.log
d_log_3740 ::
  T_SumStep_3660 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_log_3740 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step.ST.SumStep.inj′
d_inj'8242'_3744 ::
  T_SumStep_3660 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> Integer) ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_inj'8242'_3744 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step.ST.SumStep.keep
d_keep_3746 ::
  T_SumStep_3660 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_FrameKeep_6276
d_keep_3746 v0
  = case coe v0 of
      C_constructor_3750 v1 v2 v3 v4 v5 v9 v12 v13 -> coe v12
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Monoid.Step.ST.SumStep.tr
d_tr_3748 ::
  T_SumStep_3660 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_tr_3748 v0
  = case coe v0 of
      C_constructor_3750 v1 v2 v3 v4 v5 v9 v12 v13 -> coe v13
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Arm.Monoid.Step.ST.θ-subst
d_θ'45'subst_3772 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_6436 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_θ'45'subst_3772 = erased
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.own-step
d_own'45'step_3854 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Step.FoldCall.T_MonoidArch_3750 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_6436 ->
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
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImagePath.T_FoldPath_974 ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
   Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  T_SumStep_3660
d_own'45'step_3854 v0 v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                   ~v12 ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 ~v21 ~v22 ~v23 ~v24
                   ~v25 ~v26 ~v27 ~v28 ~v29 ~v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 ~v37
                   ~v38 ~v39 ~v40 ~v41 ~v42 ~v43 ~v44 ~v45 ~v46 ~v47 ~v48 v49 v50
  = du_own'45'step_3854 v0 v1 v49 v50
du_own'45'step_3854 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImagePath.T_FoldPath_974 ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
   Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  T_SumStep_3660
du_own'45'step_3854 v0 v1 v2 v3
  = coe
      du_split_3926 (coe v0) (coe v1) (coe v3)
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.d_w_1346
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImagePath.d_fo_1014
            (coe v2)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.d_n'8242'_1348
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImagePath.d_fo_1014
            (coe v2)))
      (coe
         MAlonzo.Code.Once.LinCore.Image.Simulation.d_steps_3234
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImagePath.d_path_1016
            (coe v2)))
      (coe
         MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.d_fr_1354
         (coe
            MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImagePath.d_fo_1014
            (coe v2)))
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._._.κ
d_κ_3916 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Step.FoldCall.T_MonoidArch_3750 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_6436 ->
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
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImagePath.T_FoldPath_974 ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
   Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052
d_κ_3916 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 v13
         v14 ~v15 ~v16 ~v17 ~v18 ~v19 v20 v21 ~v22 ~v23 ~v24 ~v25 ~v26 ~v27
         ~v28 ~v29 ~v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 ~v37 ~v38 ~v39 ~v40
         ~v41 ~v42 ~v43 ~v44 ~v45 ~v46 ~v47 ~v48 ~v49 ~v50
  = du_κ_3916 v13 v14 v20 v21
du_κ_3916 ::
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Key_1052
du_κ_3916 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.LinCore.Image.Machine.C_kfold_1092 v0 v2 v1 v3
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._._.split
d_split_3926 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Step.FoldCall.T_MonoidArch_3750 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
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
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  [AgdaAny] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_6436 ->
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
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImagePath.T_FoldPath_974 ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
   Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.Image.Simulation.T_StepsI_2570 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_SumStep_3660
d_split_3926 v0 v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
             ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20 ~v21 ~v22 ~v23 ~v24 ~v25
             ~v26 ~v27 ~v28 ~v29 ~v30 ~v31 ~v32 ~v33 ~v34 ~v35 ~v36 ~v37 ~v38
             ~v39 ~v40 ~v41 ~v42 ~v43 ~v44 ~v45 ~v46 ~v47 ~v48 ~v49 v50 v51 v52
             ~v53 v54 ~v55 v56 ~v57
  = du_split_3926 v0 v1 v50 v51 v52 v54 v56
du_split_3926 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  (MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
   AgdaAny -> MAlonzo.Code.Once.Res.T_Res_6) ->
  (Integer ->
   MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
   Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.Image.Simulation.T_StepsI_2570 ->
  MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImageRun.T_FoldR_1228 ->
  T_SumStep_3660
du_split_3926 v0 v1 v2 v3 v4 v5 v6
  = let v7 = coe du_uncons_3420 (coe v5) in
    coe
      (case coe v7 of
         C_uc_3388 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17
           -> let v20
                    = coe
                        MAlonzo.Code.Once.LinCore.VCode.Sim.AheadRun.du_ahead'45'step_1992
                        (coe v17) in
              coe
                (case coe v20 of
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v21 v22
                     -> case coe v22 of
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v23 v24
                            -> coe
                                 seq (coe v24)
                                 (let v25
                                        = coe
                                            v2
                                            (coe
                                               MAlonzo.Code.Once.LinCore.Events.Semantics.du_er_1172
                                               (coe v0) (coe v1)
                                               (coe
                                                  MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                                                  (coe
                                                     MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                                               (coe v3))
                                            v6 v4 in
                                  coe
                                    (case coe v25 of
                                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v26 v27
                                         -> case coe v27 of
                                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v28 v29
                                                -> case coe v29 of
                                                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v30 v31
                                                       -> case coe v31 of
                                                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v32 v33
                                                              -> case coe v32 of
                                                                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v34 v35
                                                                     -> case coe v33 of
                                                                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v36 v37
                                                                            -> case coe v37 of
                                                                                 MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v38 v39
                                                                                   -> coe
                                                                                        C_constructor_3750
                                                                                        v26
                                                                                        (coe
                                                                                           MAlonzo.Code.Once.LinCore.Events.Semantics.du_er_1172
                                                                                           (coe v0)
                                                                                           (coe v1)
                                                                                           (coe
                                                                                              MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                                                                                              (coe
                                                                                                 MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
                                                                                           (coe v3))
                                                                                        v4 v15 v21
                                                                                        v34 v38 v39
                                                                                 _ -> MAlonzo.RTE.mazUnreachableError
                                                                          _ -> MAlonzo.RTE.mazUnreachableError
                                                                   _ -> MAlonzo.RTE.mazUnreachableError
                                                            _ -> MAlonzo.RTE.mazUnreachableError
                                                     _ -> MAlonzo.RTE.mazUnreachableError
                                              _ -> MAlonzo.RTE.mazUnreachableError
                                       _ -> MAlonzo.RTE.mazUnreachableError))
                          _ -> MAlonzo.RTE.mazUnreachableError
                   _ -> MAlonzo.RTE.mazUnreachableError)
         _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.sum-step
d_sum'45'step_4048 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Step.FoldCall.T_MonoidArch_3750 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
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
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_6436 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_StepI_2606 -> T_SumStep_3660
d_sum'45'step_4048 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11 v12 v13
                   v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 ~v29
                   v30 v31 v32 v33 ~v34 ~v35 ~v36 ~v37 ~v38 ~v39 ~v40 v41 v42 ~v43
                   ~v44 ~v45 ~v46 ~v47
  = du_sum'45'step_4048
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v13 v14 v15 v16 v17 v18 v19
      v20 v21 v22 v23 v24 v25 v26 v27 v28 v30 v31 v32 v33 v41 v42
du_sum'45'step_4048 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Step.FoldCall.T_MonoidArch_3750 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_6436 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  T_SumStep_3660
du_sum'45'step_4048 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
                    v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30
                    v31 v32 v33
  = let v34
          = coe
              MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_monoidFold'45'inv_2484
              (coe v0) (coe v12) (coe v14)
              (coe
                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                 (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
              (coe v13)
              (coe
                 MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_LIST_974
                 (coe v18))
              (coe v20) in
    coe
      (case coe v34 of
         MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.C_monoid'45'inv_1178 v41
           -> coe
                du_own'45'step_3854 (coe v0) (coe v1)
                (coe
                   MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImagePath.du_foldPath_1090
                   (coe v0) (coe v1) (coe v2) (coe v12) (coe v13) (coe v14) (coe v18)
                   (coe v19) (coe v20) (coe v28) (coe v29) (coe v30) (coe v31)
                   (coe
                      MAlonzo.Code.Once.LinCore.Image.Configurations.du_see_1000
                      (coe v23))
                   (coe v24) (coe v26)
                   (coe
                      MAlonzo.Code.Once.LinCore.Image.SimulationLoop.C_ctx_474 v15 v16
                      (coe MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.du_T'8320'_6014)
                      v17 v23 v25 v21 v22))
                (coe
                   (\ v42 v43 ->
                      coe
                        MAlonzo.Code.Once.LinCore.VCode.Sim.Step.FoldCall.du_sum'45'call_4516
                        (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                        (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v14) (coe v15)
                        (coe v16) (coe v17) (coe v18) (coe v21) (coe v22) (coe v23)
                        (coe v24) (coe v25) (coe v27) (coe v28) (coe v29) (coe v30)
                        (coe v31) (coe v42) (coe v32) (coe v33)
                        (coe
                           MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.d_genS_1050
                           (coe v41))))
         _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.LinCore.VCode.Arm.Monoid.Step.ST._.nat-step
d_nat'45'step_4146 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  (MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LF_136 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
   MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
   MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
   MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
   MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Monoid.T_MonoidFold_842 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Step.FoldCall.T_MonoidArch_3750 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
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
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Cfg_1032 ->
  Integer ->
  [MAlonzo.Code.Once.LinCore.Core.Values.T_Ev_1078] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_6436 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  (MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_StepI_2606 -> T_SumStep_3660
d_nat'45'step_4146 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 ~v11 v12 v13
                   v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 ~v28 v29
                   v30 v31 v32 ~v33 ~v34 ~v35 ~v36 ~v37 ~v38 ~v39 v40 v41 ~v42 ~v43
                   ~v44 ~v45 ~v46
  = du_nat'45'step_4146
      v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v12 v13 v14 v15 v16 v17 v18 v19
      v20 v21 v22 v23 v24 v25 v26 v27 v29 v30 v31 v32 v40 v41
du_nat'45'step_4146 ::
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
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758) ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228 -> Integer) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VFun_228] ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Step.FoldCall.T_MonoidArch_3750 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Cx_730 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Defs_2570 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180 ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  [MAlonzo.Code.Once.LinCore.Core.Syntax.T_LTy_180] ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Sh_956 ->
  MAlonzo.Code.Once.SourcePath.T_SrcPath_60 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Tm_818 ->
  MAlonzo.Code.Once.LinCore.Image.Machine.T_Code'7477'_1268 ->
  MAlonzo.Code.Once.LinCore.Image.Run.T_Ret_2168 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Slots_978 ->
  MAlonzo.Code.Once.LinCore.Core.Values.T_MV_988 ->
  MAlonzo.Code.Once.LinCore.Image.Configurations.T_Stk_968 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_VState_1088 ->
  Integer ->
  MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.T_Gen_16 ->
  MAlonzo.Code.Once.LinCore.Core.Syntax.T_Sig_682 ->
  Bool ->
  MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.T_VRelated_6436 ->
  MAlonzo.Code.Once.LinCore.Image.HoldsImage.T_InvH_2700 ->
  T_SumStep_3660
du_nat'45'step_4146 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
                    v14 v15 v16 v17 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 v28 v29 v30
                    v31 v32
  = let v33
          = coe
              MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_monoidFold'45'inv_2484
              (coe v0) (coe v12) (coe v14)
              (coe
                 MAlonzo.Code.Once.LinCore.Core.Syntax.C_Bt_198
                 (coe MAlonzo.Code.Once.LinCore.Core.FlatTypes.C_int_50))
              (coe v13)
              (coe
                 MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.MonoidInversion.du_NAT_1098)
              (coe v19) in
    coe
      (coe
         seq (coe v33)
         (case coe v28 of
            MAlonzo.Code.Once.LinCore.CoreOpt.Recognise.Entry.C_g'45'lit_20 v34
              -> coe
                   du_own'45'step_3854 (coe v0) (coe v1)
                   (coe
                      MAlonzo.Code.Once.LinCore.VCode.Arm.Monoid.ImagePath.du_foldNatPath_1128
                      (coe v0) (coe v1) (coe v2) (coe v12) (coe v13) (coe v14) (coe v18)
                      (coe v19) (coe v27) (coe v34) (coe v29) (coe v30)
                      (coe
                         MAlonzo.Code.Once.LinCore.Image.Configurations.du_see_1000
                         (coe v22))
                      (coe v23) (coe v25)
                      (coe
                         MAlonzo.Code.Once.LinCore.Image.SimulationLoop.C_ctx_474 v15 v16
                         (coe MAlonzo.Code.Once.LinCore.VCode.Sim.Relation.du_T'8320'_6014)
                         v17 v22 v24 v20 v21))
                   (coe
                      (\ v35 v36 ->
                         coe
                           MAlonzo.Code.Once.LinCore.VCode.Sim.Step.FoldCall.du_nat'45'call_4626
                           (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5) (coe v6)
                           (coe v7) (coe v8) (coe v9) (coe v10) (coe v11) (coe v14) (coe v15)
                           (coe v16) (coe v17) (coe v20) (coe v21) (coe v22) (coe v23)
                           (coe v24) (coe v26) (coe v27) (coe v34) (coe v29) (coe v30)
                           (coe v35) (coe v31) (coe v32)))
            _ -> MAlonzo.RTE.mazUnreachableError))
